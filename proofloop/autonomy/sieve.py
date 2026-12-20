"""Reopen mo-375295.R1.H2.R1.H2 from the actual Lean square clauses."""
import ast
from fractions import Fraction
from math import gcd, isqrt
from pathlib import Path
from time import perf_counter
from hashlib import sha256
import json
import re
import sys

from .evolve import synthesize, compile_mask

SHA = "7fce9836248a1a962f8ac9847050688aa36c2f45d767795468e126573702e323"
SOURCE = Path(__file__).with_name("reduction.lean")


def affine(n):
    """Return coefficients of 1, x, y, where a^2=1+x and b^2=1+y."""
    if isinstance(n, ast.Constant) and type(n.value) is int:
        return n.value,0,0
    if isinstance(n, ast.BinOp):
        if isinstance(n.op, ast.Pow) and isinstance(n.left, ast.Name) and ast.unparse(n.right) == '2':
            return {'a':(1,1,0), 'b':(1,0,1)}[n.left.id]
        u,v = affine(n.left),affine(n.right)
        if isinstance(n.op, ast.Add):
            return tuple(x+y for x,y in zip(u,v))
        if isinstance(n.op, ast.Sub):
            return tuple(x-y for x,y in zip(u,v))
        if isinstance(n.op, ast.Mult) and u[1:] == (0,0):
            return tuple(u[0]*x for x in v)
    raise ValueError("unsupported statement")


def clauses():
    data = SOURCE.read_bytes().replace(b"\r\n", b"\n")
    if sha256(data).hexdigest() != SHA:
        raise ValueError("source drift")
    body = data.decode().split('def H2 : Prop :=')[1].split('set_option')[0]
    forms = [affine(ast.parse(s.replace('^','**'),mode='eval').body)
             for s in re.findall(r'IsSquare \(([^()]+)\)',body)]
    if len(forms) != body.count('IsSquare') or len(forms) != 6:
        raise ValueError("partial parse")
    # Offset generation already satisfies the clauses with a single variable.
    return [f for f in forms if f[1] and f[2]]


def offsets(bound):
    terms = []
    for m in range(2,isqrt(bound)+1):
        for n in range(1+m%2,m,2):
            a = m*m+n*n
            if a > bound:
                break
            if gcd(m,n)==1:
                terms.append((4*m*n*(m*m-n*n),a*a))
    terms.sort(key=lambda t:Fraction(*t))
    return terms


def intervals(ts):
    stop = len(ts)
    for i,(p,a) in enumerate(ts):
        while stop > i+1:
            q,b = ts[stop-1]
            if p*b + 2*q*a < a*b:
                break
            stop -= 1
        if stop <= i+1:
            break
        yield i, stop


def rows(ts, prime, square, forms):
    # A missing field inverse disables this prime for that offset.
    residues = [p*pow(a,-1,prime)%prime if a%prime else None for p,a in ts]
    groups = {k:bytearray((len(ts)+7)//8) for k in set(residues)}
    for j,k in enumerate(residues):
        groups[k][j//8] |= 1 << (j%8)
    groups = {k:int.from_bytes(b,'little') for k,b in groups.items()}
    cache = {}
    for x in groups:
        cache[x] = sum(bits for y,bits in groups.items() if x is None or y is None or
                       all(square[(c+u*x+v*y)%prime] for c,u,v in forms))
    return [cache[x] for x in residues]


def exact_pair(left,right,forms):
    p,a = left
    q,b = right
    for c,u,v in forms:
        z = c*a*b+u*p*b+v*q*a
        if z<0 or isqrt(z)**2 != z:
            return False
    return True


def indices(bits):
    while bits:
        bit = bits & -bits
        yield bit.bit_length()-1
        bits ^= bit


def initial(ts):
    return [(i,(1<<end)-(1<<(i+1))) for i,end in intervals(ts)]


def train():
    t,term,history = synthesize()
    forms = clauses()
    ts = offsets(6000)
    active = initial(ts)
    masks = {}
    for p in range(2,128):
        if any(p%d==0 for d in range(2,isqrt(p)+1)):
            continue
        square = compile_mask(t,term,p)
        masks[p] = rows(ts,p,square,forms)
    chosen = []
    while active and len(chosen)<8:
        size = sum(b.bit_count() for _,b in active)
        left,p = min((sum((b & mask[i]).bit_count() for i,b in active),p)
                     for p,mask in masks.items() if p not in chosen)
        if left == size:
            break
        history.append(dict(prime=p, before=size, after=left))
        chosen.append(p)
        active = [(i,b & masks[p][i]) for i,b in active if b & masks[p][i]]
    return chosen,history


def run(bound, primes, audit=False):
    if not 5 <= bound <= 1000000:
        raise ValueError("bound outside memory budget")
    t,term,_ = synthesize()
    forms = clauses()
    ts = offsets(bound)
    start = perf_counter()
    active = initial(ts)
    size = sum(b.bit_count() for _,b in active)
    survivors = [size]
    for m in primes:
        mask = rows(ts,m,compile_mask(t,term,m),forms)
        active = [(i,b & mask[i]) for i,b in active if b & mask[i]]
        survivors.append(sum(b.bit_count() for _,b in active))
    hits = [(i,j) for i,b in active for j in indices(b) if exact_pair(ts[i],ts[j],forms)]
    elapsed = perf_counter()-start
    reference = None
    if audit:
        start = perf_counter()
        direct = [(i,j) for i,end in intervals(ts) for j in range(i+1,end)
                  if exact_pair(ts[i],ts[j],forms)]
        reference = perf_counter()-start
        if direct != hits:
            raise ValueError("direct search mismatch")
    return dict(bound=bound, offsets=len(ts), survivors=survivors,
                hits=[(ts[i],ts[j]) for i,j in hits], filter_seconds=elapsed,
                direct_seconds=reference)


if __name__ == "__main__":
    primes,log = train()
    print(json.dumps(dict(forms=clauses(),evolution=log,primes=primes)),flush=True)
    for bound in map(int,sys.argv[1:]):
        print(json.dumps(run(bound, primes, bound<=50000)),flush=True)
