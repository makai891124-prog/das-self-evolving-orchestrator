"""Re-fetch public corpora by digest and compare every frozen selection and witness."""
from hashlib import sha256
import json
from pathlib import Path
import sys
from urllib.request import urlopen

from .external import FILES, BASE, verify
from .gate import read_data,decide,ROOT
from .freeze import build


def match_rendering(actual,expected):
    """Permit only formatting differences in a reconstructed function, preserving all AST nodes."""
    import ast
    a=actual["program"]
    b=expected["program"]
    if ast.dump(ast.parse(a))!=ast.dump(ast.parse(b)):
        raise ValueError("checker syntax tree changed")
    return dict(actual,program=b)


def replay(folder):
    frozen,old=read_data()
    folder.mkdir(parents=True,exist_ok=True)
    rebuilt=json.loads(json.dumps(build()))
    rebuilt["judge"]=match_rendering(rebuilt["judge"],frozen["judge"])
    if frozen!=rebuilt:
        raise ValueError("different training outcome")
    print("training and selection reproduced",flush=True)
    for name in FILES:
        p=folder/name
        if not p.exists():
            with urlopen(BASE+name,timeout=60) as response:
                data=response.read(200000)
            if sha256(data).hexdigest()!=old["files"][name]:
                raise ValueError("external data changed")
            with p.open("xb") as f:
                f.write(data)
        if sha256(p.read_bytes()).hexdigest()!=old["files"][name]:
            raise ValueError("wrong input")
    new,certs,failures=verify(frozen,folder)
    if new!=old:
        raise ValueError("different external outcome")
    for raw,name in ((certs,"certs"),(failures,"regressions")):
        if raw!=json.loads((ROOT/(name+".json")).read_bytes()):
            raise ValueError("certificate mismatch")
    print("confirmed",new["solutions"],"witnesses",new["regressions"],"regressions",decide(frozen,new))


if __name__=="__main__":
    replay(Path(sys.argv[1]))
