"""Issue independent Lean checks of the selected policy on the 39 historical disagreements."""
from .gate import read_data
from .landscape import search,load_judge
from .reconstruct import recover
from pathlib import Path
import sys

PRELUDE = """-- Finite certificates only. The order of each listed edge matters for its label.
namespace Summit
def incident (v : Nat) (xs : List ((Nat × Nat) × Nat)) : Nat :=
  (xs.map fun ((a,b),w) => if v == a || v == b then w else 0).sum

def check (n : Nat) (edges : List (Nat × Nat)) (weights : List Nat) : Bool :=
  weights.length == edges.length &&
  ((List.range edges.length).all fun i => weights.contains (i+1)) &&
  (edges.all fun (a,b) => a < b && b < n) &&
  edges.eraseDups.length == edges.length &&
  let sums := (List.range n).map fun v => incident v (edges.zip weights)
  sums.eraseDups.length == n

"""


def generate():
    policy,_=read_data()
    judge=load_judge(policy["judge"])
    code=PRELUDE
    proved=[]
    for row in recover()[0]:
        if row["outcome"]!="loss":
            continue
        z,_=search(row,judge,**policy["selected"])
        which="new"
        if not z:
            # The old shuffle supplied an actual witness on all 39. Keep its credit explicit.
            z,which=row["first"][0],"oldShuffle"
        name=which+"_"+row["case"].replace(".","_")
        edges=row["edges"]
        n=int(row["case"].split(".")[0])
        code+=f"theorem {name} : check {n} {edges} {z} = true := by decide\n"
        code+=f"#print axioms {name}\n\n"
        proved.append(name)
    if len(proved)!=39:
        raise ValueError("changed population")
    return code+"end Summit\n"


if __name__=="__main__":
    with Path(sys.argv[1]).open("x",encoding="utf8",newline="\n") as f:
        f.write(generate())
