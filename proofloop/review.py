"""One read-only decision per changed public review. No timer or publication API."""
from dataclasses import dataclass, asdict
from hashlib import sha256
import json
from pathlib import Path
import sys
from urllib.error import HTTPError
from urllib.request import Request, urlopen

REPO = "lefttosolve2/open-math-agents"
FORK = "makai891124-prog/open-math-agents"
AUTHOR = FORK.split("/")[0]
PR = 329214
STEP = "mo-375295.R1.H2.R1"
HEAD = "f499c8f49ba030a2dbc9e0fa9057154bb00b0fca"
BLOB = "206e688543a2ce6f3ab2ea8b8133154dfb65a9e4"
PARENT = f"reductions/{STEP}.lean"
LEAF = f"proofs/{STEP}.H1.lean"


def api(path, missing_ok=False):
    url = f"https://api.github.com/repos/{REPO}/" + path
    try:
        with urlopen(Request(url, headers={"Accept": "application/vnd.github+json",
                                           "User-Agent": "das-proofloop-review"}), timeout=25) as r:
            return json.load(r)
    except HTTPError as err:
        if missing_ok and err.code == 404:
            return None
        raise


@dataclass(frozen=True)
class Review:
    commit: str
    status: str
    check: str
    merged: bool
    on_main: str
    leaf_exists: bool

    def decision(self):
        if self.commit != HEAD:
            return "inspect_changed_commit"
        if self.check in {"failure", "timed_out", "cancelled", "action_required"}:
            return "inspect_rejection"
        if self.status == "closed" and not self.merged:
            return "inspect_closed"
        if self.check != "success":
            return "wait_for_kernel"
        if self.on_main and self.on_main != BLOB:
            return "inspect_changed_parent"
        if not self.merged or not self.on_main:
            return "wait_for_merge"
        if self.leaf_exists:
            return "archive_existing_leaf"
        return "check_leaf_eligibility"


def snapshot(fetch=api):
    pr = fetch(f"pulls/{PR}")
    if (pr["user"]["login"],pr["head"]["repo"]["full_name"],pr["base"]["ref"],
            pr["base"]["repo"]["full_name"],pr["changed_files"]) != (AUTHOR,FORK,"main",REPO,1):
        raise ValueError("wrong review identity")
    changed = fetch(f"pulls/{PR}/files")
    if len(changed) != 1 or changed[0]["filename"] != PARENT or changed[0]["sha"] != BLOB:
        raise ValueError("review content changed")
    commit = pr["head"]["sha"]
    checks = fetch(f"commits/{commit}/check-runs")["check_runs"]
    valid = [c for c in checks if c["name"] == "check" and c["head_sha"] == commit
             and c["app"]["slug"] == "github-actions"
             and c.get("html_url", "").startswith(f"https://github.com/{REPO}/actions/runs/")]
    last = max(valid, key=lambda x: x["id"], default={})
    result = last.get("conclusion") if last.get("status") == "completed" else "pending"
    parent = fetch("contents/"+PARENT+"?ref=main", missing_ok=True)
    leaf = fetch("contents/"+LEAF+"?ref=main", missing_ok=True) if parent else None
    return Review(commit,pr["state"],result or "unknown",pr["merged"],
                  (parent or {}).get("sha",""),leaf is not None)


def record(review, directory):
    body = dict(review=asdict(review), action=review.decision(), upstream=REPO,
                pr=PR, points_confirmed=None, parent_problem_solved=None)
    key = sha256(json.dumps(body,sort_keys=True).encode()).hexdigest()
    dest = Path(directory)/f"review-{key}.json"
    dest.parent.mkdir(parents=True,exist_ok=True)
    try:
        with dest.open("x",encoding="utf8") as f:
            json.dump(body,f,indent=2)
    except FileExistsError:
        if json.loads(dest.read_text(encoding="utf8")) != body:
            raise ValueError("stored review mismatch")
        return "duplicate"
    return body["action"]


if __name__ == "__main__":
    print(record(snapshot(),sys.argv[1]))
