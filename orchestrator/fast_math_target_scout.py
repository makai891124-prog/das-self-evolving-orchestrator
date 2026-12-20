"""Ultra-Parallel Fast Math Target Scout & Persistent Guidance Builder (v3.5.0).

Uses the native `goldbach-proofs-cli v2.12.0+` v3 Control-Plane client
(`goldbach_cli.v3_control.build_client`, gzip-compressed `/api/v1/desks` and
`/api/v1/tasks?summary=1&limit=200`) with strict worker throttling (`max_workers<=3`,
zero HTTP 429/426) and zero-points-weight actionability ranking (filtering out
`ProblemContourLedger` known walls and preferring low-contention `reported_users==0`
unflagged targets with zero missing local imports).

Persists a structured actionable guidance artifact `results/fast_math_target_guidance.json`
so subsequent autonomous proving cycles jump straight into formalization instead of
wasting compute comparing targets sequentially.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import Counter
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace
from typing import Any, Dict, List, Optional, Sequence, Tuple

from orchestrator.capability_problem_capturer import capture_and_rank_problems, dispatch_rejection
from orchestrator.gap_contour_transfer_engine import load_contour_ledger, verify_ledger_integrity
from orchestrator.portfolio_registry import resolve_portfolio_root


DEFAULT_SCOUT_DESKS: Tuple[str, ...] = (
    "five-flow",
    "brownian-buried-points",
    "odd-perfect",
    "written-on-the-wall",
    "twin-primes",
    "prime-certificates",
    "planar-jacobian",
    "perfect-factors-sixty-four",
    "goldbach-other",
    "optimization-constants",
    "log-rank",
    "legendre",
    "goldbach",
)


def _extract_imports(task_obj: Dict[str, Any]) -> List[str]:
    imps = task_obj.get("imports", task_obj.get("allowed_imports"))
    if not isinstance(imps, list) or not all(isinstance(x, str) and re.fullmatch(
            r"[\w']+(?:\.[\w']+)*", x) for x in imps):
        raise ValueError("imports_not_confirmed")
    return imps


def _present(lean_root: Path, imp: str) -> bool:
    name = imp.replace(".", "/")
    lib = Path(".lake/build/lib/lean") / (name + ".olean")
    return ((lean_root / (name + ".lean")).is_file() or (lean_root / lib).is_file()
            or any((pkg / lib).is_file() for pkg in (lean_root / ".lake/packages").glob("*")))


def _hard(raw: Any) -> bool:
    if isinstance(raw, dict):
        return raw.get("status") not in ("rejected", "none")
    return raw is not False


def _uncontested(row: Dict[str, Any]) -> bool:
    count = row.get("reported_users")
    return type(count) is int and count == 0 and row.get("active_claims", 0) == 0


def _can_request_detail(row: Dict[str, Any]) -> bool:
    """An incomplete index permits a GET only. It never authorizes a claim or upload."""
    if row.get("status", "open") != "open" or row.get("challenge_only") is True:
        return False
    if row.get("hard_flag") is not None and _hard(row["hard_flag"]):
        return False
    return all(row.get(k) is None or (type(row[k]) is int and row[k] == 0)
               for k in ("reported_users", "active_claims"))


def run_fast_parallel_math_scout(
    orchestrator_root: Path,
    desks: Optional[Sequence[str]] = None,
    max_per_desk: int = 200,
    max_detail_probes: int = 12,
    max_workers: int = 3,
    output_json: Optional[Path] = None,
) -> Dict[str, Any]:
    """Probe live open/ready tasks via v3 API in parallel and emit persistent actionable guidance."""
    t0 = time.perf_counter()
    port_root = resolve_portfolio_root()
    gb_dir = port_root / "goldbach-work"
    cli_pkg_root = gb_dir / "goldbach-proofs-cli"
    lean_root = gb_dir / "lean"

    if not cli_pkg_root.is_dir():
        return {
            "ok": False,
            "reason": "goldbach_proofs_cli_not_found",
            "elapsed_s": round(time.perf_counter() - t0, 2),
            "top_open_cuts": [],
        }

    if str(cli_pkg_root) not in sys.path:
        sys.path.insert(0, str(cli_pkg_root))

    from goldbach_cli.v3_control import build_client  # type: ignore

    client = build_client(SimpleNamespace(url=None, token=None, unix_socket=None, contributor_pass=None))

    # Load ledger exclusions so we NEVER waste cycles re-probing solved or known unbreakable walls
    ledger_path = orchestrator_root / "datasets" / "problem_contour_ledger_v1.jsonl"
    blocked_ids: set[str] = set()
    cards = []
    if ledger_path.is_file():
        if not verify_ledger_integrity(ledger_path)["valid"]:
            raise ValueError("invalid contour ledger")
        cards = load_contour_ledger(ledger_path)
        for rec in cards:
            out = str(rec.get("outcome", "")).upper()
            obs = str(rec.get("obstruction_class", "")).upper()
            if out in {"PROVED", "REFUTED"} or (
                out == "OBSTRUCTED_GAP"
                and obs in {
                    "LOGIC_ZFC_WALL",
                    "CI_CLOSURE_LIMIT",
                    "OPEN_FRONTIER_EQUIVALENCE",
                    "NUMERICAL_LOWER_BOUND_WALL",
                    "API_OR_THEORY_CUT_MISSING",
                }
            ):
                blocked_ids.add(str(rec.get("problem_id", "")))

    # Step 1: Single call to /api/v1/desks to discover live open desks
    live_open_desks: Dict[str, Dict[str, Any]] = {}
    try:
        dresp = client.request("GET", "/api/v1/desks")
        dlist = dresp.get("desks", dresp) if isinstance(dresp, dict) else dresp
        for d in dlist or []:
            slug = str(d.get("slug") or d.get("name") or d.get("problem") or "")
            if slug and int(d.get("open_tasks") or 0) > 0:
                live_open_desks[slug] = {
                    "open_tasks": int(d.get("open_tasks") or 0),
                    "total_tasks": int(d.get("total_tasks") or 0),
                }
    except (Exception, SystemExit) as exc:
        return {
            "ok": False,
            "reason": f"desks_fetch_failed: {str(exc)[:120]}",
            "elapsed_s": round(time.perf_counter() - t0, 2),
            "top_open_cuts": [],
        }

    if desks:
        target_desks = [d for d in desks if (not live_open_desks) or d in live_open_desks]
    else:
        # Prioritize default high-signal desks plus any newly active compact desks (open_tasks <= 25)
        compact = [s for s, meta in live_open_desks.items() if meta["open_tasks"] <= 25 and s not in DEFAULT_SCOUT_DESKS]
        target_desks = [d for d in DEFAULT_SCOUT_DESKS if d in live_open_desks] + sorted(compact)[:8]

    # Step 2: Parallel summary-mode task scan (limit<=200 with summary=1 avoids HTTP 426; max_workers<=3 avoids HTTP 429)
    workers = max(1, min(3, int(max_workers), max(1, len(target_desks))))
    desk_counts: Dict[str, Dict[str, Any]] = {}
    summary_candidates: List[Dict[str, Any]] = []

    def _scan_desk(slug: str) -> Tuple[str, Dict[str, Any], List[Dict[str, Any]]]:
        try:
            r = client.request(
                "GET",
                "/api/v1/tasks",
                params={
                    "desk": slug,
                    "status": "open",
                    "ready_only": "1",
                    "summary": "1",
                    "limit": min(200, max(10, int(max_per_desk))),
                },
            )
            tasks = list(r.get("tasks") or [])
            rows: List[Dict[str, Any]] = []
            for t in tasks:
                tid = str(t.get("id") or "")
                if not re.fullmatch(r"[A-Za-z0-9_-]+", tid) or tid in blocked_ids:
                    continue
                if not _can_request_detail(t):
                    continue
                hf = _hard(t["hard_flag"]) if t.get("hard_flag") is not None else None
                rows.append(
                    {
                        "desk": slug,
                        "gap_id": tid,
                        "hard_flag": hf,
                        "reported_users": t.get("reported_users"),
                        "open_in_desk": live_open_desks.get(slug, {}).get("open_tasks", 999),
                        "generated": "-cut-" in tid,
                        # Preserve external points ONLY as unranked diagnostic metadata (points_weight == 0.0!)
                        "external_points_metadata": t.get("points"),
                    }
                )
            meta = {
                "ready_open_scanned": len(tasks),
                "unblocked_candidates": len(rows),
                "uncontested_count": sum(1 for x in rows if x["reported_users"] == 0 and x["hard_flag"] is False),
            }
            return slug, meta, rows
        except (Exception, SystemExit) as exc:
            return slug, {"error": str(exc)[:120]}, []

    with ThreadPoolExecutor(max_workers=workers) as pool:
        for slug, meta, rows in pool.map(_scan_desk, target_desks):
            desk_counts[slug] = meta
            summary_candidates.extend(rows)

    # Zero-points-weight pre-ranking for full detail fetch:
    # 1) no hard_flag, 2) lowest active contest (`reported_users`), 3) generated sublemma or compact desk
    summary_candidates.sort(
        key=lambda x: (
            int(x["hard_flag"] is not False),
            int(x["reported_users"] is None),
            0 if x["generated"] else 1,
            x["open_in_desk"],
            x["gap_id"],
        )
    )

    # Diversify detail probes across desks (at most 3 per desk) so one huge desk cannot monopolize guidance
    detail_queue: List[Dict[str, Any]] = []
    per_desk_taken: Dict[str, int] = {}
    for cand in summary_candidates if max_detail_probes > 0 else []:
        d = cand["desk"]
        if per_desk_taken.get(d, 0) >= 3:
            continue
        detail_queue.append(cand)
        per_desk_taken[d] = per_desk_taken.get(d, 0) + 1
        if len(detail_queue) >= max(1, int(max_detail_probes)):
            break

    # Step 3: Parallel full detail fetch for top actionable targets
    def _fetch_detail(cand: Dict[str, Any]) -> Dict[str, Any]:
        gid = cand["gap_id"]
        prob = cand["desk"]
        try:
            g = client.request("GET", f"/api/v1/tasks/{gid}")
            if (g.get("id", gid) != gid or g.get("desk", prob) != prob or g.get("challenge_only") is True
                    or str(g.get("status")).lower() != "open"):
                return {"desk": prob, "gap_id": gid, "open": False, "err": f"status={g.get('status')}"}
            imps = _extract_imports(g)
            missing = [
                imp
                for imp in imps
                if not _present(lean_root, imp)
            ]
            hf_raw = g.get("hard_flag", True)
            hf = _hard(hf_raw)
            stmt = str(g.get("statement") or "")
            brief = g.get("brief") or g.get("plain_statement") or {}
            en = str(brief.get("en") or "") if isinstance(brief, dict) else str(brief)
            zh = str(brief.get("zh") or "") if isinstance(brief, dict) else ""
            return {
                "desk": prob,
                "gap_id": gid,
                "open": True,
                "generated": cand["generated"] or bool(g.get("parent_task_id") or g.get("parent_id")),
                "is_root": g.get("is_root"),
                "finite_decidable": g.get("finite_decidable") is True,
                "active_claims": g.get("active_claims", 0),
                "file": g.get("file") or g.get("file_path"),
                "module": g.get("module"),
                "imports": imps,
                "missing_local_imports": missing,
                "hard_flag": hf,
                "reported_users": g.get("reported_users"),
                "stmt_len": len(stmt),
                "statement": stmt,
                "zh": zh,
                "en": en,
                "points_weight_used": 0.0,
            }
        except (Exception, SystemExit) as exc:
            return {"desk": prob, "gap_id": gid, "open": False, "err": str(exc)[:120]}

    detail_workers = max(1, min(3, int(max_workers), max(1, len(detail_queue))))
    # Fresh detail responses, not the preceding desk index, determine eligibility.
    observed = time.time()
    with ThreadPoolExecutor(max_workers=detail_workers) as pool:
        detailed = list(pool.map(_fetch_detail, detail_queue))

    opened = [r for r in detailed if r.get("open")]
    reasons = Counter(dispatch_rejection(r) for r in opened)
    pool = [dict(r, problem_id=r["gap_id"], description=r["en"] or r["zh"] or r["gap_id"],
                 lean_statement=r["statement"]) for r in opened if dispatch_rejection(r) is None]
    ranked = capture_and_rank_problems(pool, ledger_cards=cards)["dispatch_queue"]
    by_id = {r["gap_id"]: r for r in opened}
    accepted = [dict(by_id[r["problem_id"]], cev_score=r["cev_score"]) for r in ranked]
    reasons.pop(None, None)
    if len(pool) != len(accepted):
        reasons["ledger_or_policy"] = len(pool) - len(accepted)
    if accepted and not 0 <= time.time() - observed <= 60:
        reasons["stale_observation"] = len(accepted)
        accepted = []

    payload: Dict[str, Any] = {
        "schema_version": "fast_math_target_guidance_v3",
        "ok": True,
        "points_weight": 0.0,
        "elapsed_s": round(time.perf_counter() - t0, 2),
        "live_open_desks_count": len(live_open_desks),
        "desks_scanned": target_desks,
        "desk_counts": desk_counts,
        "summary_candidates_total": len(summary_candidates),
        "detail_probed_total": len(detailed),
        "detail_errors": sum(1 for r in detailed if not r.get("open")),
        "missing_contest_evidence": sum(r.get("reported_users") is None for r in opened),
        "open_count": len(opened),
        "closed_or_err": len(detailed) - len(opened),
        "top_open_cuts": accepted[:20],
        "rejections": dict(reasons),
        "eligible_count": len(accepted),
        "observed_unix": observed,
        "recommended_next_action": (
            {
                "gap_id": accepted[0]["gap_id"],
                "desk": accepted[0]["desk"],
                "reported_users": accepted[0]["reported_users"],
                "missing_local_imports": len(accepted[0]["missing_local_imports"]),
                "next_step": "Refresh status and verify the frozen declaration locally before any foreground action.",
            }
            if accepted
            else None
        ),
    }
    payload["guidance_sha256"] = hashlib.sha256(
        json.dumps([x["gap_id"] for x in payload["top_open_cuts"]], sort_keys=True).encode("utf-8")
    ).hexdigest()[:16]

    out_path = output_json or (orchestrator_root / "results" / "fast_math_target_guidance.json")
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(payload, indent=2, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    return payload


def main() -> int:
    parser = argparse.ArgumentParser(description="Ultra-parallel v3 live math target scout & guidance builder.")
    parser.add_argument("--desks", nargs="*", default=None)
    parser.add_argument("--max-per-desk", type=int, default=200)
    parser.add_argument("--max-detail", type=int, default=12)
    parser.add_argument("--workers", type=int, default=3)
    args = parser.parse_args()
    orch = Path(__file__).resolve().parents[1]
    res = run_fast_parallel_math_scout(
        orchestrator_root=orch,
        desks=args.desks or None,
        max_per_desk=args.max_per_desk,
        max_detail_probes=args.max_detail,
        max_workers=args.workers,
    )
    print(
        json.dumps(
            {
                "ok": res["ok"],
                "points_weight": res.get("points_weight", 0.0),
                "elapsed_s": res["elapsed_s"],
                "live_open_desks_count": res.get("live_open_desks_count", 0),
                "summary_candidates_total": res.get("summary_candidates_total", 0),
                "open_count": res.get("open_count", 0),
                "top5": [
                    {
                        "desk": x["desk"],
                        "gap_id": x["gap_id"],
                        "reported_users": x["reported_users"],
                        "stmt_len": x["stmt_len"],
                        "hard_flag": x["hard_flag"],
                        "missing_imps": len(x["missing_local_imports"]),
                    }
                    for x in (res.get("top_open_cuts") or [])[:5]
                ],
            },
            indent=2,
            ensure_ascii=False,
        )
    )
    return 0 if res.get("ok") else 1


if __name__ == "__main__":
    raise SystemExit(main())
