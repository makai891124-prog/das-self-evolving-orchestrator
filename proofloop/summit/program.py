"""Small bounded data interpreter. No eval, exec, imports, file access or model callbacks."""
import ast
import operator as op
from copy import deepcopy

BINARY = {ast.Add:op.add,ast.Sub:op.sub,ast.Mult:op.mul,ast.Mod:op.mod,ast.FloorDiv:op.floordiv}
COMPARE = {ast.Eq:op.eq,ast.NotEq:op.ne,ast.Lt:op.lt,ast.LtE:op.le,ast.Gt:op.gt,ast.GtE:op.ge,
           ast.In:lambda a,b:a in b,ast.NotIn:lambda a,b:a not in b}
BUILTINS = {f.__name__:f for f in (len,abs,sorted,sum,min,max,any,all,range,zip,enumerate,reversed,
                                    set,list,tuple,dict,bool,int)}
METHODS = {list:("index","append","count","copy","pop","reverse","sort"), dict:("get","keys","values","items"),
           set:("add","discard","copy")}
LIMIT = 384


class Returned(Exception):
    pass


class Stop(Exception):
    pass


def parse(source,name):
    source = source.replace("\r","").strip()
    if "```" in source:
        source = source.split("```")[1].removeprefix("python").strip()
    if len(source)>4000:
        raise ValueError("oversized")
    tree = ast.parse(source)
    if len(tree.body)!=1 or not isinstance(tree.body[0],ast.FunctionDef):
        raise ValueError("one function required")
    f = tree.body[0]
    if (f.name!=name or f.decorator_list or f.args.defaults or f.args.vararg or f.args.kwarg
            or f.args.posonlyargs or f.args.kwonlyargs or len(list(ast.walk(f)))>400):
        raise ValueError("unsupported signature")
    return f


def check(v):
    if type(v) is int and abs(v)>10**9:
        raise ValueError("number limit")
    if type(v) in (list,tuple,set,range,dict) and len(v)>LIMIT:
        raise ValueError("collection limit")
    return v


def run(f,*args,comparisons=None,observation=None):
    env = {k.arg:v for k,v in zip(f.args.args,deepcopy(args),strict=True)}
    watched = env[f.args.args[1].arg] if observation is not None else None
    reads,parents = set(),{}
    fuel = 18000

    def tick():
        nonlocal fuel
        fuel -= 1
        if fuel<0:
            raise ValueError("fuel")

    def put(node,v):
        if isinstance(node,ast.Name):
            env[node.id] = v
        elif isinstance(node,ast.Subscript):
            obj = expr(node.value)
            key = expr(node.slice)
            if type(obj) not in (dict,list) or type(key) is not int or type(v) not in (bool,int):
                raise ValueError("not a scalar update")
            obj[key] = v
            if observation is not None and reads:
                parents.setdefault(id(obj),{}).setdefault(key,set()).update(reads)
            check(obj)
        elif isinstance(node,(ast.Tuple,ast.List)):
            for n,w in zip(node.elts,v,strict=True):
                put(n,w)
        else:
            raise ValueError("target")

    def binary(operator,a,b):
        if type(a) in (int,bool) and type(b) in (int,bool):
            return check(BINARY[type(operator)](a,b))
        if type(operator)==ast.Mult and type(a) in (list,tuple) and type(b)==int and 0<=b<=LIMIT and len(a)*b<=LIMIT:
            return a*b
        if type(operator)==ast.Add and type(a) in (list,tuple) and type(b) is type(a):
            return check(a+b)
        raise ValueError("operand types")

    def expr(n):
        tick()
        if n is None:
            return None
        if isinstance(n,ast.Constant) and type(n.value) in (int,bool,type(None)):
            return check(n.value)
        if isinstance(n,ast.Name):
            return env[n.id]
        if isinstance(n,(ast.List,ast.Tuple,ast.Set)):
            return check({ast.List:list,ast.Tuple:tuple,ast.Set:set}[type(n)](expr(x) for x in n.elts))
        if isinstance(n,ast.Dict):
            return check({expr(k):expr(v) for k,v in zip(n.keys,n.values)})
        if isinstance(n,ast.Subscript):
            obj,key = expr(n.value),expr(n.slice)
            if observation is not None and obj is watched and type(key) is int:
                reads.add(key)
            return obj[key]
        if isinstance(n,ast.Slice):
            return slice(expr(n.lower),expr(n.upper),expr(n.step))
        if isinstance(n,ast.Compare):
            prev = expr(n.left)
            for c,r in zip(n.ops,n.comparators):
                b = expr(r)
                if comparisons is not None and type(prev)==int and type(b)==int:
                    comparisons.append((n.lineno,abs(prev-b)))
                if not COMPARE[type(c)](prev,b):
                    return False
                prev = b
            return True
        if isinstance(n,ast.BinOp):
            return binary(n.op,expr(n.left),expr(n.right))
        if isinstance(n,ast.BoolOp):
            return (all if isinstance(n.op,ast.And) else any)(expr(x) for x in n.values)
        if isinstance(n,ast.UnaryOp):
            return check({ast.Not:op.not_,ast.USub:op.neg,ast.UAdd:op.pos}[type(n.op)](expr(n.operand)))
        if isinstance(n,ast.IfExp):
            return expr(n.body if expr(n.test) else n.orelse)
        if isinstance(n,ast.Call) and not n.keywords:
            args = [expr(x) for x in n.args]
            if isinstance(n.func,ast.Name):
                name = n.func.id
                if observation is not None and name=="set" and args and id(args[0]) in parents:
                    observation.append((list(args[0]),parents[id(args[0])]))
                if name=="sum" and (len(args)!=1 or not all(type(x) in (int,bool) for x in args[0])):
                    raise ValueError("non-numeric sum")
                x = BUILTINS[name](*args)
                return check(list(x) if name in ("zip","enumerate","reversed") else x)
            if isinstance(n.func,ast.Attribute):
                x = expr(n.func.value)
                method = n.func.attr
                if method not in METHODS.get(type(x),()):
                    raise ValueError("method")
                if method in ("append","add","discard") and not all(type(a) in (int,bool) for a in args):
                    raise ValueError("non-scalar")
                result = getattr(x,method)(*args)
                check(x)
                return list(result) if method in ("keys","values","items") else check(result)
        if isinstance(n,(ast.ListComp,ast.SetComp,ast.GeneratorExp,ast.DictComp)):
            out = []
            saved = env.copy()
            def loop(i):
                tick()
                if i==len(n.generators):
                    out.append((expr(n.key),expr(n.value)) if isinstance(n,ast.DictComp) else expr(n.elt))
                    check(out)
                    return
                g = n.generators[i]
                for a in expr(g.iter):
                    put(g.target,a)
                    if all(expr(cond) for cond in g.ifs):
                        loop(i+1)
            loop(0)
            env.clear()
            env.update(saved)
            return (dict(out) if isinstance(n,ast.DictComp) else
                    set(out) if isinstance(n,ast.SetComp) else out)
        raise ValueError(type(n).__name__)

    def block(body):
        for n in body:
            tick()
            if isinstance(n,ast.Return):
                raise Returned(expr(n.value))
            if isinstance(n,ast.Assign):
                v = expr(n.value)
                for target in n.targets:
                    put(target,v)
            elif isinstance(n,ast.AugAssign):
                reads.clear()
                put(n.target,binary(n.op,expr(n.target),expr(n.value)))
            elif isinstance(n,ast.Expr):
                expr(n.value)
            elif isinstance(n,ast.If):
                block(n.body if expr(n.test) else n.orelse)
            elif isinstance(n,ast.For) and not n.orelse:
                for a in expr(n.iter):
                    tick()
                    put(n.target,a)
                    try:
                        block(n.body)
                    except Stop:
                        break
            elif isinstance(n,ast.Break):
                raise Stop()
            else:
                raise ValueError(type(n).__name__)
    try:
        block(f.body)
    except Returned as result:
        return result.args[0]
    raise ValueError("missing return")
