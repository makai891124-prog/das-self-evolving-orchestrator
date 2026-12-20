"""Run the entire foreground experiment exactly once per changed input bundle."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

if __package__:
    from .tasks import ROOT
else:
    from tasks import ROOT


def file_hash(path):
    return sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def inventory(folder, source=False):
    return {p.relative_to(folder).as_posix(): file_hash(p)
            for p in sorted(folder.rglob("*")) if p.is_file()
            and p.name != "completed.json" and "__pycache__" not in p.parts
            and (not source or p.suffix in (".py", ".lean", ".json", ".smt2")
                 or p.name == "lean-toolchain")}


def event_id(payload):
    return sha256(json.dumps(payload, sort_keys=True).encode()).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf8"))


def gate(out):
    dev = read(out / "summary.json")
    held = read(out / "challenge/summary.json")
    repair = read(out / "repair/summary.json")
    if held["event_head"] != repair["source_head"] or not repair["post_test_only"]:
        raise ValueError("mixed experiment versions")
    missed = {r["key"] for r in held["results"] if r["mode"] == "learned" and not r["verified"]}
    solved, remaining = set(repair["repaired"]), set(repair["unresolved"])
    if solved & remaining or solved | remaining != missed:
        raise ValueError("unaccounted residuals")
    for key, expected in repair["repaired"].items():
        if file_hash(out / "repair" / f"tip{key}.lean") != expected:
            raise ValueError("repair hash drift")
    return dict(development=dev["totals"], held_out=held["totals"],
                post_test_repairs=sorted(solved), open=sorted(remaining),
                decision=repair["prior_decision"], auto_promoted=False)


def run(archive):
    archive = archive.resolve()
    if archive == ROOT or ROOT in archive.parents:
        raise ValueError("keep evidence outside the source tree")
    inputs = inventory(ROOT, source=True)
    key = event_id(inputs)
    out = archive / key
    marker = out / "completed.json"
    if marker.exists():
        previous = read(marker)
        if (previous["input"] != key or previous["files"] != inventory(out)
                or gate(out) != previous["result"]):
            raise ValueError("completed event changed")
        print("DUPLICATE", key, "no Lean process launched")
        return out
    if out.exists():
        raise FileExistsError("incomplete event preserved for inspection, use a fresh archive")
    print("NEW EVIDENCE", key, flush=True)

    def stage(program, *args):
        subprocess.run([sys.executable, "-B", str(ROOT / program), *map(str, args)],
                       cwd=ROOT, timeout=420, check=True)

    stage("loop.py", "run", out)
    stage("loop.py", "replay", out)
    stage("challenge.py", "run", out, out / "challenge")
    stage("challenge.py", "replay", out / "challenge")
    stage("recover.py", out / "challenge", out / "repair")
    if inventory(ROOT, source=True) != inputs:
        raise ValueError("inputs changed during this run")
    result = gate(out)
    with marker.open("x", encoding="utf8") as f:
        json.dump(dict(input=key, result=result, files=inventory(out)), f, indent=2)
        f.write("\n")
    print("COMPLETE", json.dumps(result, sort_keys=True))
    return out


if __name__ == "__main__":
    run(Path(sys.argv[1]))
