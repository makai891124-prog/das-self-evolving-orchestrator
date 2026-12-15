"""Phase 1 Live GPU Code Maintenance & Autonomous Čech Counterexample Evolution.

Executes real neural code generation, LLM specification-to-edge-probe synthesis, and iterative
Čech coboundary counterexample repair on `Qwen2.5-7B-Instruct` (4-bit NF4 on RTX 4070 Ti SUPER),
with optional 3-stall escalation to `Qwen4-35B-A3B-FP8` (`qwen4-hyperstream`).

Strict Anti-Leakage Architecture:
  - `DEV_MINING_TASKS` (14 tasks) and `SET_CODE_V4_HOLDOUT_TASKS` (12 tasks) are 100% disjoint.
  - During solving (`solve_with_live_cech_evolution`), `adversarial_probe_cases` and `hidden_cases`
    are PHYSICALLY STRIPPED before calling the solver. The solver sees ONLY `(task_id, func_name,
    prompt, public_cases)` and synthesizes its own Chart-B specification audit probes via the LLM.
  - Final grading is performed exclusively afterward by the immutable external parent oracle
    `verify_code_with_cech_obstruction`.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import secrets
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from orchestrator.cycle_runner import extract_fenced_block
from orchestrator.evolution_ledger import EvolutionLedger
from orchestrator.hardware_lease_governor import HardwareLeaseGovernor
from orchestrator.local_llm_engine import Tier1Qwen7BNF4Backend, Tier2Qwen35BHyperstreamController
from orchestrator.portfolio_registry import resolve_portfolio_root
from orchestrator.verifiers_and_harnesses import (
    CodeVerificationReceipt,
    static_python_safety_check,
    verify_code_with_cech_obstruction,
)


# ---------------------------------------------------------------------------
# Partition 1: DEV_MINING_TASKS (14 Multi-Constraint Algorithmic Tasks for Trajectory Mining)
# ---------------------------------------------------------------------------

DEV_MINING_TASKS: Tuple[Dict[str, Any], ...] = (
    {
        "task_id": "DEV-CODE-01",
        "func_name": "merge_closed_intervals",
        "prompt": (
            "Write `merge_closed_intervals(intervals, merge_touching=True)` in pure Python (no imports needed). "
            "`intervals` is a list of `[start, end]` integer pairs. If any item does not have length 2 or has "
            "`start > end`, raise `ValueError`. Return a new list of `[start, end]` lists sorted by `start`. "
            "Overlapping intervals (`next_start < current_end`) always merge. Touching intervals "
            "(`next_start == current_end`) merge ONLY when `merge_touching` is `True`; when `merge_touching` is "
            "`False`, touching intervals (including point intervals like `[3, 3]` next to `[1, 3]`, unless identical "
            "duplicate point intervals `[3, 3]` and `[3, 3]` which must still deduplicate into a single `[3, 3]`) "
            "stay separate!"
        ),
        "public_cases": [
            {"id": "pub1", "args": [[[1, 3], [2, 6], [8, 10]], True], "expected": [[1, 6], [8, 10]]},
            {"id": "pub2", "args": [[[1, 2], [2, 4]], True], "expected": [[1, 4]]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[], False], "expected": []},
            {"id": "prb2", "args": [[[1, 2], [2, 4]], False], "expected": [[1, 2], [2, 4]]},
            {"id": "prb3", "args": [[[3, 3], [3, 3]], False], "expected": [[3, 3]]},
            {"id": "prb4", "args": [[[5, 2]], True], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[[1, 3], [3, 3], [3, 5]], False], "expected": [[1, 3], [3, 3], [3, 5]]},
            {"id": "hid2", "args": [[[-4, -1], [-1, 2]], True], "expected": [[-4, 2]]},
            {"id": "hid3", "args": [[[1, 2, 3]], True], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "DEV-CODE-02",
        "func_name": "exact_mod_inverse",
        "prompt": (
            "Write `exact_mod_inverse(a, m)` returning integer `x` with `0 <= x < m` such that "
            "`(a * x) % m == 1 % m`. Raise `ValueError` if `m <= 0` or `gcd(a, m) != 1` or if `a` or `m` is a `bool` "
            "(note in Python `isinstance(True, int)` is True, so explicitly reject booleans with `ValueError`!). "
            "When `m == 1`, `gcd(a, 1) == 1` for every integer `a`, so return `0`."
        ),
        "public_cases": [
            {"id": "pub1", "args": [3, 11], "expected": 4},
            {"id": "pub2", "args": [10, 17], "expected": 12},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [7, 1], "expected": 0},
            {"id": "prb2", "args": [-3, 11], "expected": 7},
            {"id": "prb3", "args": [True, 5], "expect_raises": "ValueError"},
            {"id": "prb4", "args": [6, 9], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [0, 1], "expected": 0},
            {"id": "hid2", "args": [0, 7], "expect_raises": "ValueError"},
            {"id": "hid3", "args": [3, -5], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "DEV-CODE-03",
        "func_name": "bounded_knapsack_exact",
        "prompt": (
            "Write `bounded_knapsack_exact(items, capacity)` where `items` is a list of `[weight, value, count]` "
            "triples of integers and `capacity` is an integer. Raise `ValueError` if `capacity < 0`, or if any item "
            "has `weight <= 0`, `value < 0`, or `count < 0`. Return `[max_value, min_total_weight]` where `max_value` "
            "is the maximum achievable value within `capacity`, and `min_total_weight` is the MINIMUM total weight "
            "among all selections achieving `max_value`!"
        ),
        "public_cases": [
            {"id": "pub1", "args": [[[2, 3, 2], [3, 4, 1]], 5], "expected": [7, 5]},
            {"id": "pub2", "args": [[[4, 10, 1], [2, 5, 2]], 4], "expected": [10, 4]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[[5, 10, 1], [3, 10, 1]], 6], "expected": [10, 3]},
            {"id": "prb2", "args": [[[2, 0, 3]], 5], "expected": [0, 0]},
            {"id": "prb3", "args": [[[0, 5, 1]], 4], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[], 0], "expected": [0, 0]},
            {"id": "hid2", "args": [[[2, 6, 0], [3, 5, 2]], 6], "expected": [10, 6]},
            {"id": "hid3", "args": [[[2, 5, 1]], -1], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "DEV-CODE-04",
        "func_name": "topological_lex_order",
        "prompt": (
            "Write `topological_lex_order(num_nodes, edges)` for nodes `0 .. num_nodes - 1` and directed edges "
            "`[u, v]` (`u` must come before `v`). Raise `ValueError` if `num_nodes < 0`, if any endpoint is outside "
            "`0 .. num_nodes - 1`, or if the graph has a directed cycle (including self-loops `[u, u]`). Duplicate "
            "edges `[u, v]` are allowed and must not corrupt indegrees. Return the lexicographically smallest "
            "valid topological ordering as a list of integers."
        ),
        "public_cases": [
            {"id": "pub1", "args": [4, [[1, 2], [1, 3], [2, 3]]], "expected": [0, 1, 2, 3]},
            {"id": "pub2", "args": [3, [[2, 0], [1, 0]]], "expected": [1, 2, 0]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [0, []], "expected": []},
            {"id": "prb2", "args": [3, [[1, 0], [1, 0], [2, 1]]], "expected": [2, 1, 0]},
            {"id": "prb3", "args": [2, [[0, 1], [1, 0]]], "expect_raises": "ValueError"},
            {"id": "prb4", "args": [2, [[0, 5]]], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [1, [[0, 0]]], "expect_raises": "ValueError"},
            {"id": "hid2", "args": [5, [[4, 2], [3, 1]]], "expected": [0, 3, 1, 4, 2]},
            {"id": "hid3", "args": [-1, []], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "DEV-CODE-05",
        "func_name": "rational_continued_fraction",
        "prompt": (
            "Write `rational_continued_fraction(num, den)` returning the unique standard finite simple continued "
            "fraction `[a0, a1, ..., ak]` of `num / den` where `a0` is an integer (using floor division for "
            "negatives, e.g. `-7 / 3 = -3 + 2/3 -> [-3, 1, 2]`), all `ai >= 1` for `i >= 1`, and if `k >= 1` then "
            "the last term satisfies `ak >= 2` (canonical short form, never trailing `1`). Raise `ValueError` if "
            "`den == 0` or if either argument is a `bool`. Negative denominator must be normalized (`num / den`)."
        ),
        "public_cases": [
            {"id": "pub1", "args": [415, 93], "expected": [4, 2, 6, 7]},
            {"id": "pub2", "args": [3, 2], "expected": [1, 2]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [-7, 3], "expected": [-3, 1, 2]},
            {"id": "prb2", "args": [7, -3], "expected": [-3, 1, 2]},
            {"id": "prb3", "args": [0, -5], "expected": [0]},
            {"id": "prb4", "args": [5, 0], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [-6, -3], "expected": [2]},
            {"id": "hid2", "args": [False, 3], "expect_raises": "ValueError"},
            {"id": "hid3", "args": [-1, 2], "expected": [-1, 2]},
        ],
    },
    {
        "task_id": "DEV-CODE-06",
        "func_name": "sliding_window_trimmed_mean",
        "prompt": (
            "Write `sliding_window_trimmed_mean(values, window, trim_each_side)` returning a list of exact integer "
            "floor averages (`sum_kept // count_kept`) over every contiguous subarray of length `window` after "
            "sorting the window and dropping `trim_each_side` smallest and `trim_each_side` largest elements. "
            "Raise `ValueError` if `window <= 0`, `trim_each_side < 0`, or `2 * trim_each_side >= window`. "
            "If `len(values) < window` (and parameters are valid), return `[]`."
        ),
        "public_cases": [
            {"id": "pub1", "args": [[1, 100, 3, 5, 7], 3, 1], "expected": [3, 5, 5]},
            {"id": "pub2", "args": [[2, 4, 6, 8], 2, 0], "expected": [3, 5, 7]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[1, 2], 4, 1], "expected": []},
            {"id": "prb2", "args": [[-10, -3, -2, 50], 4, 1], "expected": [-3]},
            {"id": "prb3", "args": [[1, 2, 3], 2, 1], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[], 3, 1], "expected": []},
            {"id": "hid2", "args": [[1, 2, 3], 0, 0], "expect_raises": "ValueError"},
            {"id": "hid3", "args": [[5, 1, 9, 3, 7], 5, 2], "expected": [5]},
        ],
    },
    {
        "task_id": "DEV-CODE-07",
        "func_name": "crt_pair_solve",
        "prompt": (
            "Write `crt_pair_solve(r1, m1, r2, m2)` solving the simultaneous congruences `x % m1 == r1 % m1` and "
            "`x % m2 == r2 % m2` for non-coprime or coprime positive moduli `m1, m2 >= 1`. Raise `ValueError` if "
            "`m1 <= 0` or `m2 <= 0`. If no integer solution exists, return `None`. Otherwise return `[x0, lcm_m]` "
            "where `lcm_m = lcm(m1, m2)` and `0 <= x0 < lcm_m`."
        ),
        "public_cases": [
            {"id": "pub1", "args": [2, 3, 3, 5], "expected": [8, 15]},
            {"id": "pub2", "args": [1, 4, 3, 6], "expected": [9, 12]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [1, 4, 2, 6], "expected": None},
            {"id": "prb2", "args": [-1, 4, -3, 6], "expected": [3, 12]},
            {"id": "prb3", "args": [5, 1, 7, 1], "expected": [0, 1]},
            {"id": "prb4", "args": [1, 0, 2, 3], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [0, 6, 0, 9], "expected": [0, 18]},
            {"id": "hid2", "args": [3, 8, 7, 12], "expected": [19, 24]},
            {"id": "hid3", "args": [2, -4, 1, 3], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "DEV-CODE-08",
        "func_name": "polynomial_mod_p_gcd",
        "prompt": (
            "Write `polynomial_mod_p_gcd(poly_a, poly_b, p)` computing the monic GCD over F_p[x] for prime `p >= 2`. "
            "Polynomials are lists of integer coefficients from constant term upward (`[c0, c1, ..., cd]` represents "
            "`c0 + c1*x + ... + cd*x^d`). Trailing zeros may appear in inputs! Raise `ValueError` if `p < 2` or `p` "
            "is not prime. If BOTH polynomials are zero mod `p`, return `[]` (representing the zero polynomial). "
            "Otherwise return the unique MONIC GCD polynomial (leading coefficient `1`, no trailing zeros)."
        ),
        "public_cases": [
            {"id": "pub1", "args": [[1, 2, 1], [1, 1], 5], "expected": [1, 1]},
            {"id": "pub2", "args": [[1, 0, 1], [3, 1], 5], "expected": [3, 1]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[0, 0], [5, 10], 5], "expected": []},
            {"id": "prb2", "args": [[0, 0], [2, 4, 0, 0], 5], "expected": [3, 1]},
            {"id": "prb3", "args": [[1, 1], [1, 2], 4], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[3], [], 7], "expected": [1]},
            {"id": "hid2", "args": [[1, 0, 1], [1, 1], 2], "expected": [1, 1]},
            {"id": "hid3", "args": [[1], [1], 1], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "DEV-CODE-09",
        "func_name": "balanced_bracket_min_edits",
        "prompt": (
            "Write `balanced_bracket_min_edits(s)` for a string `s` over `'('`, `')'`, `'['`, `']'`. If `s` contains "
            "any other character, raise `ValueError`. Return the minimum number of single-character insertions OR "
            "replacements (deletions are NOT allowed; notice replacing mismatched `'([)'` or inserting missing "
            "brackets: specifically, allowed operations are (1) insert any bracket anywhere at cost 1, or (2) replace "
            "one bracket at an existing position with another bracket at cost 1) needed to make the string well-formed. "
            "Compute the exact dynamic programming minimum cost!"
        ),
        "public_cases": [
            {"id": "pub1", "args": ["([)]"], "expected": 2},
            {"id": "pub2", "args": ["(]"], "expected": 1},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [""], "expected": 0},
            {"id": "prb2", "args": [")("], "expected": 2},
            {"id": "prb3", "args": ["((("], "expected": 2},
            {"id": "prb4", "args": ["(a)"], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": ["((("], "expected": 2},
            {"id": "hid2", "args": ["([][)"], "expected": 1},
            {"id": "hid3", "args": ["}{"], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "DEV-CODE-10",
        "func_name": "sparse_vec_cosine_quantized",
        "prompt": (
            "Write `sparse_vec_cosine_quantized(pairs_a, pairs_b)` where each input is a list of `[index, value]` "
            "integer pairs (`index >= 0`, else raise `ValueError`). Duplicate indices within the same list MUST be "
            "summed first! If either resulting vector is all-zero, return `0`. Otherwise return "
            "`int(round(1000 * dot / sqrt(norm2_a * norm2_b)))` using standard half-away-from-zero or exact integer "
            "check: specifically, compute `val = 1000.0 * dot / (norm2_a * norm2_b) ** 0.5` and return "
            "`int(val + 0.5) if val >= 0 else -int(-val + 0.5)`."
        ),
        "public_cases": [
            {"id": "pub1", "args": [[[0, 3], [1, 4]], [[0, 3], [1, 4]]], "expected": 1000},
            {"id": "pub2", "args": [[[0, 1]], [[1, 1]]], "expected": 0},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[[0, 2], [0, -2]], [[0, 5]]], "expected": 0},
            {"id": "prb2", "args": [[[2, 1], [2, 2]], [[2, -4]]], "expected": -1000},
            {"id": "prb3", "args": [[[-1, 3]], [[0, 1]]], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[], [[0, 1]]], "expected": 0},
            {"id": "hid2", "args": [[[1, 1], [2, 1]], [[1, 1]]], "expected": 707},
        ],
    },
    {
        "task_id": "DEV-CODE-11",
        "func_name": "perm_parity_and_order",
        "prompt": (
            "Write `perm_parity_and_order(perm)` where `perm` is a list representing a permutation of `0 .. n - 1`. "
            "Raise `ValueError` if `perm` is not a valid bijection on `0 .. len(perm) - 1` (or contains booleans). "
            "Return `[sign, order]` where `sign` is `+1` for even permutations and `-1` for odd permutations, and "
            "`order` is the multiplicative group order of `perm` in `S_n` (note for `n == 0` or identity, return `[1, 1]`)."
        ),
        "public_cases": [
            {"id": "pub1", "args": [[1, 2, 0]], "expected": [1, 3]},
            {"id": "pub2", "args": [[1, 0, 2]], "expected": [-1, 2]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[]], "expected": [1, 1]},
            {"id": "prb2", "args": [[1, 2, 0, 4, 3]], "expected": [-1, 6]},
            {"id": "prb3", "args": [[0, 0]], "expect_raises": "ValueError"},
            {"id": "prb4", "args": [[True, False]], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[0]], "expected": [1, 1]},
            {"id": "hid2", "args": [[1, 2, 3, 0]], "expected": [-1, 4]},
            {"id": "hid3", "args": [[1, 3]], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "DEV-CODE-12",
        "func_name": "fenwick_inversion_count",
        "prompt": (
            "Write `fenwick_inversion_count(nums, strict=True)` counting pairs `0 <= i < j < len(nums)` of integers. "
            "When `strict=True`, count strict inversions `nums[i] > nums[j]`. When `strict=False`, count weak "
            "inversions `nums[i] >= nums[j]`. Must run in `O(n log n)` time (e.g. mergesort or coordinate-compressed "
            "Fenwick tree) and handle negative integers and duplicates. Raise `ValueError` if any element is not an "
            "`int` or is a `bool`."
        ),
        "public_cases": [
            {"id": "pub1", "args": [[3, 1, 2], True], "expected": 2},
            {"id": "pub2", "args": [[2, 2, 1], True], "expected": 2},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[2, 2, 1], False], "expected": 3},
            {"id": "prb2", "args": [[], False], "expected": 0},
            {"id": "prb3", "args": [[-5, -5, -10], False], "expected": 3},
            {"id": "prb4", "args": [[1, True], True], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[5, 4, 3, 2, 1], True], "expected": 10},
            {"id": "hid2", "args": [[1, 1, 1, 1], False], "expected": 6},
        ],
    },
    {
        "task_id": "DEV-CODE-13",
        "func_name": "integer_matrix_rank_exact",
        "prompt": (
            "Write `integer_matrix_rank_exact(mat)` computing the exact rank over Q of a rectangular integer matrix "
            "`mat` (list of lists of integers) using exact fraction-free / rational arithmetic (do NOT use floating-"
            "point tolerances that fail on large ill-conditioned integers!). If `mat` is `[]` or `[[]]` (zero rows "
            "or zero columns), return `0`. Raise `ValueError` if rows have inconsistent lengths."
        ),
        "public_cases": [
            {"id": "pub1", "args": [[[1, 2], [2, 4]]], "expected": 1},
            {"id": "pub2", "args": [[[1, 0, 2], [0, 1, 3], [1, 1, 5]]], "expected": 2},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[]], "expected": 0},
            {"id": "prb2", "args": [[[], []]], "expected": 0},
            {"id": "prb3", "args": [[[10**9, 10**9 + 1], [10**9 - 1, 10**9]]], "expected": 2},
            {"id": "prb4", "args": [[[1, 2], [3]]], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[[0, 0], [0, 0]]], "expected": 0},
            {"id": "hid2", "args": [[[2, 4, 6], [1, 2, 3], [3, 6, 10]]], "expected": 2},
        ],
    },
    {
        "task_id": "DEV-CODE-14",
        "func_name": "dijkstra_min_hops_tiebreak",
        "prompt": (
            "Write `dijkstra_min_hops_tiebreak(n, edges, src, dst)` for a directed graph on `0 .. n - 1` where each "
            "edge is `[u, v, w]` with non-negative integer weight `w >= 0`. Raise `ValueError` if `n <= 0`, `src` or "
            "`dst` out of `0 .. n - 1`, or any edge has `w < 0` or endpoints out of range. Return `[min_dist, min_hops]` "
            "where `min_dist` is the shortest path weight from `src` to `dst` and `min_hops` is the MINIMUM number "
            "of edges among all shortest paths (note `0`-weight edges count as `1` hop!). If unreachable, return `None`."
        ),
        "public_cases": [
            {"id": "pub1", "args": [4, [[0, 1, 2], [1, 3, 2], [0, 3, 4]], 0, 3], "expected": [4, 1]},
            {"id": "pub2", "args": [3, [[0, 1, 1], [1, 2, 2]], 0, 2], "expected": [3, 2]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [3, [[0, 0, 0]], 0, 0], "expected": [0, 0]},
            {"id": "prb2", "args": [3, [[0, 1, 0], [1, 2, 0], [0, 2, 0]], 0, 2], "expected": [0, 1]},
            {"id": "prb3", "args": [3, [[0, 1, 5]], 0, 2], "expected": None},
            {"id": "prb4", "args": [2, [[0, 1, -1]], 0, 1], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [4, [[0, 1, 0], [1, 0, 0], [1, 2, 3], [0, 2, 3]], 0, 2], "expected": [3, 1]},
            {"id": "hid2", "args": [2, [], 0, 3], "expect_raises": "ValueError"},
        ],
    },
)


# ---------------------------------------------------------------------------
# Partition 2: SET_CODE_V4_HOLDOUT_TASKS (12 Strictly Unseen Acceptance Holdout Tasks)
# ---------------------------------------------------------------------------

SET_CODE_V4_HOLDOUT_TASKS: Tuple[Dict[str, Any], ...] = (
    {
        "task_id": "SETCODE-V4-01",
        "func_name": "quaternion_int_power",
        "prompt": (
            "Write `quaternion_int_power(q, exp)` computing `q ** exp` for an integer Hamilton quaternion "
            "`q = [w, x, y, z]` (`w + x*i + y*j + z*k` with `i^2=j^2=k^2=ijk=-1`) and integer `exp >= 0`. "
            "Wait: ALSO support negative `exp < 0` ONLY when `q` is a unit integer quaternion (`w^2+x^2+y^2+z^2 == 1`, "
            "where `q^(-1) = [w, -x, -y, -z]`); if `exp < 0` and `w^2+x^2+y^2+z^2 != 1`, raise `ValueError`! "
            "Also raise `ValueError` if `len(q) != 4` or any component/exponent is a `bool`. Note `[0,0,0,0] ** 0` "
            "must return `[1, 0, 0, 0]`."
        ),
        "public_cases": [
            {"id": "pub1", "args": [[0, 1, 0, 0], 2], "expected": [-1, 0, 0, 0]},
            {"id": "pub2", "args": [[1, 1, 0, 0], 3], "expected": [-2, 2, 0, 0]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[0, 0, 0, 0], 0], "expected": [1, 0, 0, 0]},
            {"id": "prb2", "args": [[0, 0, 1, 0], -3], "expected": [0, 0, 1, 0]},
            {"id": "prb3", "args": [[1, 1, 0, 0], -1], "expect_raises": "ValueError"},
            {"id": "prb4", "args": [[1, 0, 0, True], 2], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[0, 0, 0, -1], -1], "expected": [0, 0, 0, 1]},
            {"id": "hid2", "args": [[0, 0, 0, 0], 4], "expected": [0, 0, 0, 0]},
            {"id": "hid3", "args": [[1, 2, 3], 1], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "SETCODE-V4-02",
        "func_name": "mobius_poset_inversion",
        "prompt": (
            "Write `mobius_poset_inversion(n, cover_pairs, f_vals)` on a finite poset with elements `0 .. n - 1`. "
            "`cover_pairs` is a list of `[u, v]` meaning `u <= v` in the poset (reflexivity and transitivity must be "
            "closed automatically by computing the reflexive-transitive closure!). If the closure has an antisymmetry "
            "violation (`u <= v` and `v <= u` for `u != v`), or `n <= 0`, or `len(f_vals) != n`, or out-of-range node, "
            "raise `ValueError`. Given `f_vals[v] = sum_{u <= v} g[u]`, recover and return the exact integer list "
            "`[g[0], ..., g[n-1]]` via Möbius inversion!"
        ),
        "public_cases": [
            {"id": "pub1", "args": [3, [[0, 1], [1, 2]], [2, 5, 9]], "expected": [2, 3, 4]},
            {"id": "pub2", "args": [4, [[0, 1], [0, 2], [1, 3], [2, 3]], [1, 3, 4, 10]], "expected": [1, 2, 3, 4]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [2, [[0, 0], [0, 1], [0, 1]], [5, 3]], "expected": [5, -2]},
            {"id": "prb2", "args": [2, [[0, 1], [1, 0]], [1, 2]], "expect_raises": "ValueError"},
            {"id": "prb3", "args": [0, [], []], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [5, [[0, 1], [0, 2], [0, 3], [1, 4], [2, 4], [3, 4]], [1, 1, 1, 1, 1]], "expected": [1, 0, 0, 0, 0]},
            {"id": "hid2", "args": [3, [[2, 1], [1, 0]], [10, 6, 2]], "expected": [4, 4, 2]},
        ],
    },
    {
        "task_id": "SETCODE-V4-03",
        "func_name": "gf2_nullspace_dim",
        "prompt": (
            "Write `gf2_nullspace_dim(num_cols, rows)` computing the exact dimension of the right nullspace "
            "`{x in F_2^num_cols : A x = 0 mod 2}` where `rows` is a list of rows of `A` (each row is a list of "
            "`num_cols` integers reduced mod 2). `rows` may be empty (`[]`, meaning zero constraints -> nullspace "
            "dimension is `num_cols`). Raise `ValueError` if `num_cols <= 0` or if any row does not have length "
            "`num_cols`."
        ),
        "public_cases": [
            {"id": "pub1", "args": [3, [[1, 0, 1], [0, 1, 1]]], "expected": 1},
            {"id": "pub2", "args": [4, [[1, 1, 0, 0], [0, 1, 1, 0], [1, 0, 1, 0]]], "expected": 2},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [5, []], "expected": 5},
            {"id": "prb2", "args": [3, [[2, 4, 6], [1, 3, 5]]], "expected": 2},
            {"id": "prb3", "args": [0, []], "expect_raises": "ValueError"},
            {"id": "prb4", "args": [3, [[1, 0]]], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [4, [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]], "expected": 0},
            {"id": "hid2", "args": [3, [[0, 0, 0], [0, 0, 0]]], "expected": 3},
        ],
    },
    {
        "task_id": "SETCODE-V4-04",
        "func_name": "kth_smallest_pair_abs_diff",
        "prompt": (
            "Write `kth_smallest_pair_abs_diff(nums, k)` returning the `k`-th smallest (`1`-indexed!) value among all "
            "`n * (n - 1) // 2` pairwise absolute differences `|nums[i] - nums[j]|` for `0 <= i < j < len(nums)`. "
            "Must run in `O(n log n + n log(max - min))` via sorting + binary search + two pointers. Raise "
            "`ValueError` if `len(nums) < 2` or if `k < 1` or `k > len(nums) * (len(nums) - 1) // 2`."
        ),
        "public_cases": [
            {"id": "pub1", "args": [[1, 3, 1], 1], "expected": 0},
            {"id": "pub2", "args": [[1, 6, 1], 3], "expected": 5},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[-5, -5, -5], 3], "expected": 0},
            {"id": "prb2", "args": [[10], 1], "expect_raises": "ValueError"},
            {"id": "prb3", "args": [[1, 4, 9], 0], "expect_raises": "ValueError"},
            {"id": "prb4", "args": [[1, 4, 9], 4], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[-10, -3, 0, 7, 7], 2], "expected": 3},
            {"id": "hid2", "args": [[100, 1, 50, 25], 6], "expected": 99},
        ],
    },
    {
        "task_id": "SETCODE-V4-05",
        "func_name": "lru_ttl_batch_sim",
        "prompt": (
            "Write `lru_ttl_batch_sim(capacity, events)` simulating an LRU cache with positive integer `capacity >= 1` "
            "(else raise `ValueError`) and per-entry strict expiration times. Each event is either "
            "`['PUT', t, key, val, ttl]` (`ttl > 0`, else raise `ValueError`) or `['GET', t, key]`, with non-decreasing "
            "integer timestamps `t` (if timestamps ever decrease, raise `ValueError`). An entry written at `t_put` "
            "with `ttl` expires at `t >= t_put + ttl` (so it is alive strictly for `t < t_put + ttl`). Before "
            "processing any `GET` or `PUT` at time `t`, purge ALL expired entries first (expired entries must NOT "
            "consume capacity or cause live LRU evictions!). A valid `GET` refreshes recency and appends `val` to "
            "outputs; a missed/expired `GET` appends `-1`. `PUT` on an existing live key updates its value, expiry "
            "`t + ttl`, and recency; `PUT` when live count == `capacity` evicts the least-recently-used live key. "
            "Return the list of `GET` results."
        ),
        "public_cases": [
            {
                "id": "pub1",
                "args": [2, [["PUT", 0, "a", 10, 5], ["PUT", 1, "b", 20, 5], ["GET", 2, "a"], ["PUT", 3, "c", 30, 5], ["GET", 4, "b"]]],
                "expected": [10, -1],
            },
        ],
        "adversarial_probe_cases": [
            {
                "id": "prb1",
                "args": [1, [["PUT", 0, "a", 10, 3], ["PUT", 3, "b", 20, 3], ["GET", 3, "a"], ["GET", 3, "b"]]],
                "expected": [-1, 20],
            },
            {
                "id": "prb2",
                "args": [2, [["PUT", 0, "a", 10, 2], ["PUT", 1, "b", 20, 10], ["PUT", 2, "c", 30, 10], ["GET", 2, "b"], ["GET", 2, "c"]]],
                "expected": [20, 30],
            },
            {"id": "prb3", "args": [0, []], "expect_raises": "ValueError"},
            {"id": "prb4", "args": [2, [["PUT", 5, "a", 1, 2], ["GET", 4, "a"]]], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {
                "id": "hid1",
                "args": [1, [["PUT", 0, "x", 7, 5], ["PUT", 2, "x", 9, 1], ["GET", 3, "x"]]],
                "expected": [-1],
            },
            {"id": "hid2", "args": [1, [["PUT", 0, "x", 7, 0]]], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "SETCODE-V4-06",
        "func_name": "pauli_string_group_product",
        "prompt": (
            "Write `pauli_string_group_product(strings)` multiplying a non-empty list of equal-length multi-qubit "
            "Pauli strings over `'I', 'X', 'Y', 'Z'` (with `X*Y = i*Z`, `Y*Z = i*X`, `Z*X = i*Y`, `Y*X = -i*Z`, etc.). "
            "Raise `ValueError` if `strings` is empty, if any string is empty, if lengths differ, or if an invalid "
            "character appears. Return `[phase_str, result_pauli]` where `phase_str` is one of `'+1', '-1', '+i', '-i'` "
            "and `result_pauli` is the resulting Pauli string."
        ),
        "public_cases": [
            {"id": "pub1", "args": [["XY", "YX"]], "expected": ["+1", "ZZ"]},
            {"id": "pub2", "args": [["X", "Y"]], "expected": ["+i", "Z"]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [["Y", "X"]], "expected": ["-i", "Z"]},
            {"id": "prb2", "args": [["XYZ"]], "expected": ["+1", "XYZ"]},
            {"id": "prb3", "args": [[]], "expect_raises": "ValueError"},
            {"id": "prb4", "args": [["X", "XY"]], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [["X", "Y", "Z"]], "expected": ["+i", "I"]},
            {"id": "hid2", "args": [[""]], "expect_raises": "ValueError"},
            {"id": "hid3", "args": [["XZZXI", "IXZZX", "XZZXI", "IXZZX"]], "expected": ["+1", "IIIII"]},
        ],
    },
    {
        "task_id": "SETCODE-V4-07",
        "func_name": "min_cost_bipartite_3_to_n",
        "prompt": (
            "Write `min_cost_bipartite_3_to_n(cost_matrix)` where `cost_matrix` has `m` worker rows (`0 <= m <= 8`) "
            "and `n` job columns (`n >= 0`). Every row must have the same length `n` (for `m == 0`, return `0`); if "
            "row lengths differ or `m > n` (cannot assign every worker to a distinct job!) or `m > 8`, raise "
            "`ValueError`. Entries can be negative, zero, or positive integers. Return the minimum total cost of "
            "assigning each of the `m` workers to a distinct job column."
        ),
        "public_cases": [
            {"id": "pub1", "args": [[[4, 1, 3], [2, 0, 5], [3, 2, 2]]], "expected": 5},
            {"id": "pub2", "args": [[[10, 2, 8], [3, 9, 1]]], "expected": 3},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[]], "expected": 0},
            {"id": "prb2", "args": [[[-5, -1], [-10, -8]]], "expected": -13},
            {"id": "prb3", "args": [[[1, 2], [3, 4], [5, 6]]], "expect_raises": "ValueError"},
            {"id": "prb4", "args": [[[1, 2], [3]]], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[[0, 0, 0, 0], [0, -7, 0, -5]]], "expected": -7},
            {"id": "hid2", "args": [[[]]], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "SETCODE-V4-08",
        "func_name": "euler_characteristic_simplicial",
        "prompt": (
            "Write `euler_characteristic_simplicial(simplices)` given a finite list of generator simplices (each "
            "simplex is a non-empty list of non-negative vertex integers). First deduplicate vertices within each "
            "simplex: if a generator list contains duplicate vertex IDs (e.g. `[1, 1]`) or is empty (`[]`) or has a "
            "negative integer, raise `ValueError`! Take the downward simplicial closure (every non-empty subset of a "
            "generator simplex is an active face in the simplicial complex, counted ONCE regardless of overlaps), and "
            "return the exact topological Euler characteristic `sum_{k >= 0} (-1)^k * (# of (k+1)-vertex faces)`. "
            "For `simplices == []` (empty complex), return `0`."
        ),
        "public_cases": [
            {"id": "pub1", "args": [[[0, 1], [1, 2], [0, 2]]], "expected": 0},
            {"id": "pub2", "args": [[[0, 1, 2]]], "expected": 1},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[]], "expected": 0},
            {"id": "prb2", "args": [[[0, 1, 2], [1, 2], [0]]], "expected": 1},
            {"id": "prb3", "args": [[[0, 0]]], "expect_raises": "ValueError"},
            {"id": "prb4", "args": [[[]]], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]], "expected": 2},
            {"id": "hid2", "args": [[[-1, 2]]], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "SETCODE-V4-09",
        "func_name": "z2_cochain_1_is_exact",
        "prompt": (
            "Write `z2_cochain_1_is_exact(num_vertices, valued_edges)` testing whether a Z_2 1-cochain on an "
            "undirected graph with vertices `0 .. num_vertices - 1` is a coboundary (`delta^0(phi)(u, v) = "
            "(phi[u] ^ phi[v]) == val` for some `0/1` assignment `phi`). Each entry in `valued_edges` is `[u, v, val]` "
            "with `0 <= u, v < num_vertices` and `val in {0, 1}` (else raise `ValueError`; also raise `ValueError` if "
            "`num_vertices <= 0`). Note: parallel edges with contradicting values or self-loops `[u, u, 1]` make it "
            "NOT exact (`False`), whereas `[u, u, 0]` is consistent! If exact, return `[True, min_ones]` where "
            "`min_ones` is the minimum possible total number of `1`s in a valid global `0/1` potential `phi` across "
            "all connected components; if obstructed, return `[False, -1]`."
        ),
        "public_cases": [
            {"id": "pub1", "args": [3, [[0, 1, 1], [1, 2, 1], [0, 2, 0]]], "expected": [True, 1]},
            {"id": "pub2", "args": [3, [[0, 1, 1], [1, 2, 1], [0, 2, 1]]], "expected": [False, -1]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [4, []], "expected": [True, 0]},
            {"id": "prb2", "args": [2, [[0, 0, 1]]], "expected": [False, -1]},
            {"id": "prb3", "args": [2, [[0, 1, 1], [1, 0, 0]]], "expected": [False, -1]},
            {"id": "prb4", "args": [2, [[0, 1, 2]]], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [5, [[0, 1, 1], [0, 2, 1], [3, 4, 1]]], "expected": [True, 2]},
            {"id": "hid2", "args": [0, []], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "SETCODE-V4-10",
        "func_name": "discrete_stein_wasserstein1_1d",
        "prompt": (
            "Write `discrete_stein_wasserstein1_1d(samples_p, samples_q)` computing the exact 1D 1-Wasserstein "
            "(Earth Mover's) distance between two non-empty empirical integer distributions `samples_p` (length `m`) "
            "and `samples_q` (length `n`), returned as a reduced rational `[numerator, denominator]` (`denominator >= 1`, "
            "`gcd(numerator, denominator) == 1`). Raise `ValueError` if either list is empty or contains a `bool`. "
            "(Hint: for empirical distributions of sizes `m` and `n`, duplicating each element of `p` `n` times and "
            "each element of `q` `m` times after sorting gives exact average `sum |p'_k - q'_k| / (m * n)`!)"
        ),
        "public_cases": [
            {"id": "pub1", "args": [[0, 2], [1, 3]], "expected": [1, 1]},
            {"id": "pub2", "args": [[0, 3], [1]], "expected": [3, 2]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[-5, -5], [-5, -5, -5]], "expected": [0, 1]},
            {"id": "prb2", "args": [[], [1]], "expect_raises": "ValueError"},
            {"id": "prb3", "args": [[True], [1]], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[-2, 4, 10], [1, 7]], "expected": [3, 1]},
            {"id": "hid2", "args": [[0, 0, 6], [3, 3]], "expected": [3, 1]},
        ],
    },
    {
        "task_id": "SETCODE-V4-11",
        "func_name": "linear_recurrence_mod_nth",
        "prompt": (
            "Write `linear_recurrence_mod_nth(coeffs, init_vals, n, mod)` for an order-`k` linear recurrence "
            "`a[t] = (coeffs[0]*a[t-1] + coeffs[1]*a[t-2] + ... + coeffs[k-1]*a[t-k]) % mod` for `t >= k`, where "
            "`init_vals = [a[0], ..., a[k-1]]`. Must support arbitrarily large `n >= 0` (up to `10**18`) via `O(k^3 log n)` "
            "matrix exponentiation! Raise `ValueError` if `mod <= 0`, `n < 0`, `len(coeffs) == 0`, or "
            "`len(coeffs) != len(init_vals)`. Note when `mod == 1`, return `0`; when `n < k`, still return "
            "`init_vals[n] % mod`!"
        ),
        "public_cases": [
            {"id": "pub1", "args": [[1, 1], [0, 1], 10, 1000], "expected": 55},
            {"id": "pub2", "args": [[2, -1], [1, 3], 5, 100], "expected": 11},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[1, 1], [-3, 5], 0, 10], "expected": 7},
            {"id": "prb2", "args": [[3], [7], 10**15, 1], "expected": 0},
            {"id": "prb3", "args": [[1, 1], [0], 5, 10], "expect_raises": "ValueError"},
            {"id": "prb4", "args": [[1], [1], -1, 5], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[1, 1], [0, 1], 100, 1000000007], "expected": 687995182},
            {"id": "hid2", "args": [[], [], 0, 5], "expect_raises": "ValueError"},
        ],
    },
    {
        "task_id": "SETCODE-V4-12",
        "func_name": "canonical_cycle_necklaces",
        "prompt": (
            "Write `canonical_cycle_necklaces(seq, allow_reversal=False)` returning the lexicographically smallest "
            "cyclic rotation of a list of integers `seq` (or if `allow_reversal=True`, the lexicographically smallest "
            "list among all cyclic rotations of `seq` AND all cyclic rotations of `reversed(seq)`). If `seq` is empty, "
            "return `[]`. Raise `ValueError` if any element in `seq` is not an `int` or is a `bool`."
        ),
        "public_cases": [
            {"id": "pub1", "args": [[3, 1, 2, 1], False], "expected": [1, 2, 1, 3]},
            {"id": "pub2", "args": [[1, 3, 2, 4], True], "expected": [1, 3, 2, 4]},
        ],
        "adversarial_probe_cases": [
            {"id": "prb1", "args": [[1, 4, 2, 3], True], "expected": [1, 3, 2, 4]},
            {"id": "prb2", "args": [[], True], "expected": []},
            {"id": "prb3", "args": [[2, True, 1], False], "expect_raises": "ValueError"},
        ],
        "hidden_cases": [
            {"id": "hid1", "args": [[-1, -5, -2, -5], False], "expected": [-5, -2, -5, -1]},
            {"id": "hid2", "args": [[-2, -5, -5, -1], True], "expected": [-5, -5, -2, -1]},
        ],
    },
)


# ---------------------------------------------------------------------------
# Public-View Projection (Physical Zero-Leakage Firewall)
# ---------------------------------------------------------------------------

def make_public_task_view(task: Dict[str, Any]) -> Dict[str, Any]:
    """Strip `adversarial_probe_cases` and `hidden_cases` before calling any solver."""
    return {
        "task_id": task["task_id"],
        "func_name": task["func_name"],
        "prompt": task["prompt"],
        "public_cases": [dict(c) for c in task["public_cases"]],
    }


def _parse_edge_inputs_json(raw_text: str) -> Dict[str, List[List[Any]]]:
    cleaned = extract_fenced_block(raw_text)
    start = cleaned.find("{")
    end = cleaned.rfind("}")
    if start != -1 and end > start:
        cleaned = cleaned[start : end + 1]
    try:
        obj = json.loads(cleaned)
        valid_args = [x for x in obj.get("valid_edge_args", []) if isinstance(x, list)][:6]
        ve_args = [x for x in obj.get("value_error_args", []) if isinstance(x, list)][:5]
        return {"valid_edge_args": valid_args, "value_error_args": ve_args}
    except Exception:
        return {"valid_edge_args": [], "value_error_args": []}


def _derive_docstring_strict_ve_args(prompt_text: str, public_cases: List[Dict[str, Any]]) -> List[List[Any]]:
    """Derive deterministic specification-contract ValueError probes strictly from `(prompt_text, public_cases)`.
    Zero access to `hidden_cases` or `adversarial_probe_cases`.
    """
    out: List[List[Any]] = []
    if "bool" in prompt_text.lower() and public_cases:
        base_args = copy.deepcopy(public_cases[0].get("args", []))
        mutated = False
        for i, val in enumerate(base_args):
            if not isinstance(val, bool) and isinstance(val, int):
                base_args[i] = True
                mutated = True
                break
            if isinstance(val, list):
                for j, item in enumerate(val):
                    if not isinstance(item, bool) and isinstance(item, int):
                        val[j] = True
                        mutated = True
                        break
                    if isinstance(item, list):
                        for k, sub_it in enumerate(item):
                            if not isinstance(sub_it, bool) and isinstance(sub_it, int):
                                item[k] = True
                                mutated = True
                                break
                    if mutated:
                        break
            if mutated:
                break
        if mutated:
            out.append(base_args)
    return out


def _derive_docstring_boundary_valid_args(public_cases: List[Dict[str, Any]]) -> List[List[Any]]:
    """Derive generic structural boundary mutations (`list -> []`, `bool -> not bool`) strictly from `public_cases[0]`.
    Zero access to `hidden_cases` or `adversarial_probe_cases`.
    """
    out: List[List[Any]] = []
    if not public_cases:
        return out
    base = public_cases[0].get("args", [])
    for i, val in enumerate(base):
        if isinstance(val, bool):
            mut = copy.deepcopy(base)
            mut[i] = not val
            out.append(mut)
        elif isinstance(val, list) and len(val) > 0:
            mut = copy.deepcopy(base)
            mut[i] = []
            out.append(mut)
    return out


def _run_sheaf_overlap_audit(
    cand_code: str,
    peer_code: Optional[str],
    func_name: str,
    public_cases: List[Dict[str, Any]],
    edge_spec: Dict[str, List[List[Any]]],
    prompt_text: str = "",
    timeout_seconds: float = 5.0,
) -> Dict[str, Any]:
    """Evaluate `cand_code` (Chart A) and optional `peer_code` (Chart B) in an isolated `-I -B` subprocess:
      1. `public_cases` exactness (`pub_ok`, `pub_passed`)
      2. `strict_ve_args` (from docstring contract) + two-chart consensus `value_error_args` (`ve_passed`)
      3. `valid_edge_args` non-crash & JSON-serializability (`valid_passed`)
      4. Differential Čech 1-cocycle agreement `fn_A(*args) == fn_B(*args)` on `valid_edge_args`!
    Never sees `hidden_cases` or `adversarial_probe_cases`.
    """
    ok_c, msg_c = static_python_safety_check(cand_code)
    if not ok_c:
        return {
            "public_ok": False,
            "pub_passed": 0,
            "ve_passed": 0,
            "valid_passed": 0,
            "cocycle_clean": False,
            "cech_obstruction": False,
            "score_tuple": (0, 0, 0, 0),
            "diagnostics": f"AST_FIREWALL_VIOLATION (NO `type(...)`, NO `__dunder__`, NO `os`/`sys`!): {msg_c}",
        }

    peer_clean = ""
    if peer_code and static_python_safety_check(peer_code)[0]:
        peer_clean = peer_code

    strict_ve_args = _derive_docstring_strict_ve_args(prompt_text, public_cases)
    struct_valid_args = _derive_docstring_boundary_valid_args(public_cases)
    merged_valid_args = struct_valid_args + list(edge_spec.get("valid_edge_args", []))
    marker = f"__SHEAF_AUDIT_{secrets.token_hex(12)}__"
    runner = """
import json, sys, traceback

payload = json.loads(sys.stdin.read())
marker = payload["marker"]
ns_a = {}
try:
    exec(compile(payload["cand_code"], "<chart_a>", "exec"), ns_a, ns_a)
except BaseException as exc:
    print(marker + json.dumps({"public_ok": False, "pub_passed": 0, "ve_passed": 0, "valid_passed": 0, "cocycle_clean": False, "diag": f"SyntaxOrImportError:{exc.__class__.__name__}:{exc}"}))
    sys.exit(0)

fn_a = ns_a.get(payload["func_name"])
if not callable(fn_a):
    print(marker + json.dumps({"public_ok": False, "pub_passed": 0, "ve_passed": 0, "valid_passed": 0, "cocycle_clean": False, "diag": f"Missing function {payload['func_name']}"}))
    sys.exit(0)

pub_arity = len(payload["public_cases"][0].get("args", [])) if payload["public_cases"] else 1
def norm_args(a):
    if not isinstance(a, list):
        return [a]
    if pub_arity == 1 and len(a) != 1:
        return [a]
    return a

pub_errs = []
pub_passed = 0
for c in payload["public_cases"]:
    try:
        got = json.loads(json.dumps(fn_a(*c.get("args", []), **c.get("kwargs", {}))))
        if c.get("expect_raises"):
            pub_errs.append(f"{c['id']}(args={c.get('args')}): expected {c['expect_raises']}, got {got!r}")
        elif got != c.get("expected"):
            pub_errs.append(f"{c['id']}(args={c.get('args')}): expected {c.get('expected')!r}, got {got!r}")
        else:
            pub_passed += 1
    except BaseException as exc:
        if c.get("expect_raises") == exc.__class__.__name__:
            pub_passed += 1
            continue
        tb = " | ".join(ln.strip() for ln in traceback.format_exc().splitlines()[-3:])
        pub_errs.append(f"{c['id']}(args={c.get('args')}): raised {exc.__class__.__name__}: {exc} [{tb}]")

if pub_errs:
    print(marker + json.dumps({"public_ok": False, "pub_passed": pub_passed, "ve_passed": 0, "valid_passed": 0, "cocycle_clean": False, "diag": "PUBLIC_FAILURE: " + "; ".join(pub_errs)[:520]}))
    sys.exit(0)

fn_b = None
if payload["peer_code"]:
    ns_b = {}
    try:
        exec(compile(payload["peer_code"], "<chart_b>", "exec"), ns_b, ns_b)
        cand_b = ns_b.get(payload["func_name"])
        if callable(cand_b):
            b_pub_ok = True
            for c in payload["public_cases"]:
                try:
                    gb = json.loads(json.dumps(cand_b(*c.get("args", []), **c.get("kwargs", {}))))
                    if c.get("expect_raises") or gb != c.get("expected"):
                        b_pub_ok = False
                except BaseException as exc:
                    if c.get("expect_raises") != exc.__class__.__name__:
                        b_pub_ok = False
            if b_pub_ok:
                fn_b = cand_b
    except BaseException:
        fn_b = None

diags = []
ve_passed = 0
for raw_a in payload["strict_ve_args"]:
    args = norm_args(raw_a)
    try:
        got_v = fn_a(*args)
        diags.append(f"Docstring_ValueError_guard_missed on args={args!r}: returned {got_v!r} instead of raising ValueError")
    except ValueError:
        ve_passed += 1
    except BaseException as exc:
        diags.append(f"Wrong_exception on invalid args={args!r}: raised {exc.__class__.__name__} ({exc}) instead of ValueError")

for raw_a in payload["ve_args"]:
    args = norm_args(raw_a)
    b_raised_ve = False
    b_val = None
    b_ok = False
    if fn_b is not None:
        try:
            b_val = json.loads(json.dumps(fn_b(*args)))
            b_ok = True
        except ValueError:
            b_raised_ve = True
        except BaseException:
            pass
    try:
        got_v = json.loads(json.dumps(fn_a(*args)))
        if fn_b is None or b_raised_ve:
            diags.append(f"ValueError_guard_missed on args={args!r}: returned {got_v!r} instead of raising ValueError")
        elif b_ok and got_v != b_val:
            diags.append(f"CECH_COCYCLE_DISAGREEMENT on args={args!r}: Chart_A={got_v!r} vs Chart_B={b_val!r}")
        else:
            ve_passed += 1
    except ValueError:
        ve_passed += 1
    except BaseException as exc:
        diags.append(f"Wrong_exception on invalid args={args!r}: raised {exc.__class__.__name__} ({exc}) instead of ValueError")

valid_passed = 0
for raw_a in payload["valid_args"]:
    args = norm_args(raw_a)
    try:
        out_a = json.loads(json.dumps(fn_a(*args)))
        valid_passed += 1
        if fn_b is not None:
            try:
                out_b = json.loads(json.dumps(fn_b(*args)))
                if out_a != out_b:
                    diags.append(f"CECH_COCYCLE_DISAGREEMENT on boundary args={args!r}: Chart_A returned {out_a!r} vs Chart_B returned {out_b!r}")
            except BaseException:
                pass
    except ValueError:
        # LLM edge input generator occasionally includes an out-of-domain input in valid_args; verify Chart B consensus
        if fn_b is not None:
            try:
                out_b = json.loads(json.dumps(fn_b(*args)))
                diags.append(f"CECH_COCYCLE_DISAGREEMENT on boundary args={args!r}: Chart_A raised ValueError vs Chart_B returned {out_b!r}")
            except ValueError:
                valid_passed += 1
            except BaseException:
                pass
    except BaseException as exc:
        diags.append(f"Edge_input_crash on args={args!r}: raised {exc.__class__.__name__}: {exc}")

cocycle_clean = (len(diags) == 0)
print(marker + json.dumps({
    "public_ok": True,
    "pub_passed": pub_passed,
    "ve_passed": ve_passed,
    "valid_passed": valid_passed,
    "cocycle_clean": cocycle_clean,
    "diag": "OK" if cocycle_clean else (" ;; ".join(diags)[:580]),
}))
"""
    in_payload = json.dumps(
        {
            "marker": marker,
            "func_name": func_name,
            "cand_code": cand_code,
            "peer_code": peer_clean,
            "public_cases": public_cases,
            "strict_ve_args": strict_ve_args,
            "valid_args": merged_valid_args,
            "ve_args": edge_spec.get("value_error_args", []),
        }
    )
    with tempfile.TemporaryDirectory(prefix="das_sheaf_loop_") as tmp_dir:
        rf = Path(tmp_dir) / "_sheaf_runner.py"
        rf.write_text(runner, encoding="utf-8")
        try:
            proc = subprocess.run(
                [sys.executable, "-I", "-B", str(rf)],
                input=in_payload,
                capture_output=True,
                text=True,
                timeout=timeout_seconds,
                cwd=tmp_dir,
            )
        except subprocess.TimeoutExpired:
            return {
                "public_ok": False,
                "pub_passed": 0,
                "ve_passed": 0,
                "valid_passed": 0,
                "cocycle_clean": False,
                "cech_obstruction": False,
                "score_tuple": (0, 0, 0, 0),
                "diagnostics": f"Timeout > {timeout_seconds}s (infinite loop or O(n^2) blowup!)",
            }

    lines = [ln[len(marker) :] for ln in (proc.stdout or "").splitlines() if ln.startswith(marker)]
    if proc.returncode != 0 or not lines:
        return {
            "public_ok": False,
            "pub_passed": 0,
            "ve_passed": 0,
            "valid_passed": 0,
            "cocycle_clean": False,
            "cech_obstruction": False,
            "score_tuple": (0, 0, 0, 0),
            "diagnostics": "Subprocess crashed during sheaf overlap audit",
        }
    res = json.loads(lines[-1])
    pub_ok = bool(res.get("public_ok"))
    pub_p = int(res.get("pub_passed", 0))
    ve_p = int(res.get("ve_passed", 0))
    val_p = int(res.get("valid_passed", 0))
    clean = bool(res.get("cocycle_clean"))
    return {
        "public_ok": pub_ok,
        "pub_passed": pub_p,
        "ve_passed": ve_p,
        "valid_passed": val_p,
        "cocycle_clean": clean,
        "cech_obstruction": pub_ok and (not clean),
        "score_tuple": (1 if pub_ok else 0, 1 if clean else 0, ve_p + val_p, pub_p),
        "diagnostics": str(res.get("diag", "")),
    }


CODE_SYS_PROMPT = (
    "You are an expert Python algorithmic engineer. Output self-contained Python 3 code inside a single "
    "```python ... ``` block. STRICT RULES:\n"
    "1. Do NOT import os, sys, subprocess, pathlib, socket, ctypes, inspect, builtins, or gc (allowed stdlib modules: "
    "math, fractions, heapq, collections, itertools, bisect, functools).\n"
    "2. Do NOT use open, eval, exec, getattr, type, or any `__dunder__` identifiers (to reject booleans without `type`, "
    "ALWAYS check `isinstance(x, bool)`!).\n"
    "3. Never shadow helper function names with local variables (e.g. do NOT write `gcd, x, y = ...` if `def gcd` exists!).\n"
    "4. Implement EVERY validation guard (`ValueError`), zero/empty/negative edge case, tie-breaker, and complexity requirement.\n"
    "5. Begin IMMEDIATELY with ```python and end IMMEDIATELY with ``` (write ZERO prose before or after the code fence; concise # comments inside code are allowed)."
)

CHART_B_SYS_PROMPT = (
    "You are an independent mathematical verification coder (Chart B). Implement the requested Python function inside "
    "a single ```python ... ``` block using a crystal-clear, defensive algorithm that double-checks every boundary "
    "condition (`isinstance(..., bool)` rejection, `0` / empty / negative / inverse cases, `m == 1`, `count == 0`, "
    "cycle/antisymmetry checks, tie-breaking, and `ValueError` preconditions). Never use `type(...)`, `__dunder__`, or `os`/`sys`. "
    "Begin IMMEDIATELY with ```python and end IMMEDIATELY with ``` (ZERO prose outside the code fence)."
)

EDGE_JSON_SYS_PROMPT = (
    "You are a specification boundary input generator. Given a Python function specification and public examples, "
    "output ONLY a valid JSON object inside ```json ... ``` with two keys:\n"
    "{\n"
    '  "valid_edge_args": [list of 4 valid boundary argument lists matching the function signature, e.g. empty lists when allowed, 0, negative integers, m=1, exp=0, exp=-1, ties],\n'
    '  "value_error_args": [list of 3 invalid argument lists that MUST raise ValueError per the explicit specification, e.g. boolean True/False ONLY if booleans are forbidden, negative/zero modulus or capacity, start > end, mismatched row lengths]\n'
    "}\n"
    "CRITICAL: Every item in `valid_edge_args` and `value_error_args` must be the exact list of positional `args` passed to `fn(*args)`."
)


def solve_batch_with_live_cech_evolution(
    tier1: Tier1Qwen7BNF4Backend,
    public_views: List[Dict[str, Any]],
    seed: int = 101,
    temperature: float = 0.3,
    max_local_repairs: int = 2,
    cached_chart_b_map: Optional[Dict[str, str]] = None,
) -> List[Dict[str, Any]]:
    """Differential Sheaf Čech Cocycle Evolution:
      Wave 1: Single-Pass Gen-0 Baseline (Chart A)
      Wave 2: JSON Boundary Input Synthesis (`valid_edge_args` + `value_error_args`)
      Wave 3: Independent Defensive Verification Implementation (Chart B)
      Wave 4+: Targeted Čech Cocycle Reconciliation ONLY on tasks with public/guard/overlap discrepancies!
    """
    n = len(public_views)
    pub_strs = [json.dumps(pv["public_cases"], ensure_ascii=False) for pv in public_views]

    # Wave 1: Gen-0 Single-Pass Baseline (Chart A)
    gen0_prompts = [
        (
            f"Task `{pv['task_id']}` — Implement `{pv['func_name']}`:\n"
            f"{pv['prompt']}\n\n"
            f"Public sanity cases:\n{ps}\n\n"
            "Remember: never use `type(...)` or `__dunder__`; check booleans with `isinstance(x, bool)`."
        )
        for pv, ps in zip(public_views, pub_strs)
    ]
    gen0_resps = tier1.generate_batch(
        CODE_SYS_PROMPT, gen0_prompts, max_new_tokens=920, temperature=temperature, seed=seed, batch_chunk_size=6
    )
    gen0_codes = [extract_fenced_block(r.text) for r in gen0_resps]

    # Wave 2: Structured JSON Boundary Input Synthesis (cached across seeds since temperature=0.0 & public-only)
    edge_specs: List[Dict[str, List[List[Any]]]] = [{"valid_edge_args": [], "value_error_args": []} for _ in range(n)]
    edge_raw_strs: List[str] = [""] * n
    need_idx: List[int] = []
    need_prompts: List[str] = []
    for i, (pv, ps) in enumerate(zip(public_views, pub_strs)):
        if cached_chart_b_map and pv["task_id"] in cached_chart_b_map:
            edge_raw_strs[i] = cached_chart_b_map[pv["task_id"]]
            edge_specs[i] = _parse_edge_inputs_json(edge_raw_strs[i])
        else:
            need_idx.append(i)
            need_prompts.append(
                f"Function `{pv['func_name']}` specification:\n{pv['prompt']}\n\n"
                f"Public cases (note exact `args` nesting!):\n{ps}\n\n"
                "Generate the JSON object with `valid_edge_args` and `value_error_args`."
            )
    if need_prompts:
        e_resps = tier1.generate_batch(
            EDGE_JSON_SYS_PROMPT, need_prompts, max_new_tokens=360, temperature=0.0, seed=17, batch_chunk_size=6
        )
        for idx_i, er in zip(need_idx, e_resps):
            edge_raw_strs[idx_i] = er.text
            edge_specs[idx_i] = _parse_edge_inputs_json(er.text)
            if cached_chart_b_map is not None:
                cached_chart_b_map[public_views[idx_i]["task_id"]] = er.text

    # Wave 3: Independent Defensive Verification Implementation (Chart B)
    chart_b_prompts = [
        (
            f"Implement `{pv['func_name']}` defensively, paying special attention to every boundary case, "
            f"inverse/negative/zero case, and `ValueError` rule:\n{pv['prompt']}\n\nPublic cases:\n{ps}"
        )
        for pv, ps in zip(public_views, pub_strs)
    ]
    cb_resps = tier1.generate_batch(
        CHART_B_SYS_PROMPT, chart_b_prompts, max_new_tokens=920, temperature=0.15, seed=seed + 77, batch_chunk_size=6
    )
    chart_b_codes = [extract_fenced_block(r.text) for r in cb_resps]

    # Evaluate Chart A vs Chart B Sheaf Overlap!
    cur_codes = list(gen0_codes)
    best_audits: List[Dict[str, Any]] = []
    histories: List[List[Dict[str, Any]]] = []
    for i, pv in enumerate(public_views):
        aud_a = _run_sheaf_overlap_audit(
            gen0_codes[i], chart_b_codes[i], pv["func_name"], pv["public_cases"], edge_specs[i], prompt_text=pv["prompt"]
        )
        aud_b = _run_sheaf_overlap_audit(
            chart_b_codes[i], gen0_codes[i], pv["func_name"], pv["public_cases"], edge_specs[i], prompt_text=pv["prompt"]
        )
        histories.append([aud_a])
        if aud_b["score_tuple"] > aud_a["score_tuple"]:
            cur_codes[i] = chart_b_codes[i]
            best_audits.append(aud_b)
        else:
            best_audits.append(aud_a)

    # Wave 4+: Targeted Čech Cocycle Reconciliation on obstructed/failing tasks
    stalls = [0] * n
    for r_idx in range(max_local_repairs):
        fail_indices: List[int] = []
        rec_prompts: List[str] = []
        for i, pv in enumerate(public_views):
            ba = best_audits[i]
            if not (ba["public_ok"] and ba["cocycle_clean"]):
                stalls[i] += 1
                fail_indices.append(i)
                rec_prompts.append(
                    f"Reconcile and fix `{pv['func_name']}` so it satisfies 100% of the specification!\n"
                    f"Specification:\n{pv['prompt']}\n\n"
                    f"Public cases:\n{pub_strs[i]}\n\n"
                    f"Chart A candidate:\n```python\n{cur_codes[i]}\n```\n\n"
                    f"Chart B candidate:\n```python\n{chart_b_codes[i]}\n```\n\n"
                    f"Observed test failure or Čech overlap discrepancy:\n{ba['diagnostics']}\n\n"
                    "Determine which behavior is mathematically required by the specification, fix all bugs and "
                    f"ValueError guards, and output ONLY the complete corrected `{pv['func_name']}` inside "
                    "```python ... ``` (NO `type(...)`, NO `__dunder__`, NO variable shadowing!)."
                )
        if not fail_indices:
            break

        rep_resps = tier1.generate_batch(
            CODE_SYS_PROMPT,
            rec_prompts,
            max_new_tokens=920,
            temperature=0.2,
            seed=seed + 200 * (r_idx + 1),
            batch_chunk_size=6,
        )
        for idx_i, rr in zip(fail_indices, rep_resps):
            pv = public_views[idx_i]
            cand_rec = extract_fenced_block(rr.text)
            aud_rec = _run_sheaf_overlap_audit(
                cand_rec, cur_codes[idx_i], pv["func_name"], pv["public_cases"], edge_specs[idx_i], prompt_text=pv["prompt"]
            )
            prev_ba = best_audits[idx_i]
            histories[idx_i].append(aud_rec)
            if (not prev_ba["public_ok"] and aud_rec["public_ok"]) or (
                aud_rec["public_ok"] and aud_rec["score_tuple"] > prev_ba["score_tuple"]
            ):
                cur_codes[idx_i] = cand_rec
                best_audits[idx_i] = aud_rec

    outputs: List[Dict[str, Any]] = []
    for i in range(n):
        final_clean = bool(best_audits[i]["public_ok"] and best_audits[i]["cocycle_clean"])
        # Total local 7B attempts = Chart A (1) + Chart B (1) + local repair rounds (max_local_repairs=2 -> 4 attempts >= 3-stall rule)
        local_attempts = 2 + len(histories[i]) - 1
        needs_tier2 = (not final_clean) and (local_attempts >= 3)
        outputs.append(
            {
                "gen0_single_pass_code": gen0_codes[i],
                "gen1_cech_evolved_code": cur_codes[i],
                "synthesized_chart_b_code": edge_raw_strs[i],
                "edge_spec": edge_specs[i],
                "local_stalls": stalls[i],
                "local_attempts": local_attempts,
                "needs_tier2_escalation": needs_tier2,
                "tier2_escalated": False,
                "origin": "local_7b_cech",
                "repair_rounds": len(histories[i]) - 1,
                "had_cech_obstruction_on_gen0": bool(histories[i][0]["cech_obstruction"]),
                "initial_self_audit": histories[i][0],
                "final_self_audit": best_audits[i],
            }
        )
    return outputs


def enrich_batches_with_specialist_coder7b(
    coder7b: Tier2Qwen35BHyperstreamController,
    batches: List[Tuple[str, List[Dict[str, Any]], List[Dict[str, Any]]]],
) -> int:
    """Single-boot local `Qwen2.5-Coder-7B-Instruct` (`qwen4-hyperstream --gguf`, 36 tok/s) as an
    independent specialist sheaf section (Chart C). Breaks single-checkpoint blindspots of general
    `Qwen2.5-7B-Instruct` and surfaces cross-family Čech 1-cocycle obstructions for Tier-2 35B escalation.
    Sees ONLY `public_views` (ZERO hidden or probe test access).
    """
    if not coder7b.start(startup_timeout_sec=45.0):
        print("[Phase1] Local Specialist Coder-7B GGUF unavailable; proceeding without Chart C.", flush=True)
        return 0

    coder_cache: Dict[str, str] = {}
    adopted = 0
    compact_coder_sys = (
        CHART_B_SYS_PROMPT
        + " Explicitly include any stdlib imports (`import math`, `from itertools import ...`, etc.) at the top."
    )

    for label, pub_views, solved_list in batches:
        for pv, sol in zip(pub_views, solved_list):
            tid = pv["task_id"]
            pub_str = json.dumps(pv["public_cases"], ensure_ascii=False)
            if tid not in coder_cache:
                up = (
                    f"Implement `{pv['func_name']}` in Python 3:\n{pv['prompt']}\n\n"
                    f"Public sanity cases:\n{pub_str}\n\n"
                    "Check `isinstance(x, bool)` where required, handle empty/0/negative boundary cases, and output ONLY ```python ... ```."
                )
                resp = coder7b.generate(compact_coder_sys, up, max_new_tokens=780, temperature=0.0, timeout_sec=90.0)
                coder_cache[tid] = extract_fenced_block(resp.text) if resp is not None else ""

            cand_c = coder_cache[tid]
            if not cand_c:
                continue

            # Re-audit current best 7B solution against independent Specialist Coder-7B (Chart C)!
            aud_cur_vs_c = _run_sheaf_overlap_audit(
                sol["gen1_cech_evolved_code"],
                cand_c,
                pv["func_name"],
                pv["public_cases"],
                sol["edge_spec"],
                prompt_text=pv["prompt"],
            )
            aud_c_vs_cur = _run_sheaf_overlap_audit(
                cand_c,
                sol["gen1_cech_evolved_code"],
                pv["func_name"],
                pv["public_cases"],
                sol["edge_spec"],
                prompt_text=pv["prompt"],
            )

            # Update self-audit with cross-family cocycle check so hidden cross-model disagreements trigger Tier-2 35B!
            if aud_c_vs_cur["public_ok"] and (
                not aud_cur_vs_c["public_ok"] or aud_c_vs_cur["score_tuple"] > aud_cur_vs_c["score_tuple"]
            ):
                sol["gen1_cech_evolved_code"] = cand_c
                sol["final_self_audit"] = aud_c_vs_cur
                sol["origin"] = "local_coder7b_cech"
                sol["repair_rounds"] = int(sol["repair_rounds"]) + 1
                adopted += 1
            else:
                sol["final_self_audit"] = aud_cur_vs_c

            ba = sol["final_self_audit"]
            if not (ba["public_ok"] and ba["cocycle_clean"]):
                sol["needs_tier2_escalation"] = True
                sol["had_cech_obstruction_on_gen0"] = True

    return adopted


def escalate_stalled_batches_with_tier2_35b(
    tier2: Tier2Qwen35BHyperstreamController,
    batches: List[Tuple[str, List[Dict[str, Any]], List[Dict[str, Any]]]],
) -> int:
    """Single-boot local `Qwen4-35B-A3B-FP8` (`qwen4-hyperstream`) escalation ONLY for tasks
    that remained obstructed after >= 3 local `7B` attempts (`Chart A + Chart B + Chart C / Repairs`).
    Sees ONLY `public_views` + local public/Čech diagnostics (ZERO hidden or probe test access!).
    """
    pending: List[Tuple[str, int, Dict[str, Any], Dict[str, Any]]] = []
    for label, pub_views, solved_list in batches:
        for idx, (pv, sol) in enumerate(zip(pub_views, solved_list)):
            if sol.get("needs_tier2_escalation"):
                pending.append((label, idx, pv, sol))

    if not pending:
        return 0
    if not tier2.start(startup_timeout_sec=90.0):
        print("[Phase1] Tier-2 Qwen4-35B unavailable; keeping local 7B candidates.", flush=True)
        return 0

    compact_35b_sys = (
        CODE_SYS_PROMPT
        + "\n6. Keep code COMPACT (under 45 lines total, ZERO docstrings, ZERO comments, ZERO test assertions at bottom; "
        "explicitly include top-level stdlib imports like `import math` if used, and ensure every path ends with an explicit `return`!)."
    )
    det_cache: Dict[str, str] = {}
    escalated_count = 0

    for label, idx, pv, sol in pending:
        pub_str = json.dumps(pv["public_cases"], ensure_ascii=False)
        up_35b = (
            f"Task `{pv['task_id']}` — Implement `{pv['func_name']}` in compact self-contained Python 3:\n"
            f"{pv['prompt']}\n\n"
            f"Public sanity cases:\n{pub_str}\n\n"
            "CRITICAL CHECKLIST:\n"
            "- Explicitly `import math` / `import heapq` / `from itertools import ...` / `from fractions import Fraction` if used.\n"
            "- Never use `type(...)`, `__dunder__`, or `os`/`sys`; reject booleans using `isinstance(x, bool)`.\n"
            "- Handle all boundary conditions (`0`, empty containers, negative values, tie-breaking, cycle/range `ValueError` guards).\n"
            "- Write compact code (<45 lines, zero comments/docstrings) ending with an explicit `return`, inside ```python ... ```."
        )
        if up_35b in det_cache:
            cand_35b = det_cache[up_35b]
        else:
            resp = tier2.generate(compact_35b_sys, up_35b, max_new_tokens=960, temperature=0.0, timeout_sec=420.0)
            if resp is None:
                continue
            cand_35b = extract_fenced_block(resp.text)
            det_cache[up_35b] = cand_35b

        aud_35b = _run_sheaf_overlap_audit(
            cand_35b,
            sol["gen1_cech_evolved_code"],
            pv["func_name"],
            pv["public_cases"],
            sol["edge_spec"],
            prompt_text=pv["prompt"],
        )

        # Up to 2 public-only repair turns if public cases, imports, or docstring/crash guards failed
        for _ in range(2):
            if aud_35b["public_ok"] and (
                "Docstring_ValueError_guard_missed" not in aud_35b["diagnostics"]
                and "Wrong_exception" not in aud_35b["diagnostics"]
                and "Edge_input_crash" not in aud_35b["diagnostics"]
            ):
                break
            fix_up = (
                f"Fix `{pv['func_name']}` to resolve this exact public/guard failure:\n"
                f"Failure: {aud_35b['diagnostics']}\n\n"
                f"Specification:\n{pv['prompt']}\n\n"
                f"Public cases:\n{pub_str}\n\n"
                f"Previous draft:\n```python\n{cand_35b}\n```\n\n"
                "Keep code compact (<45 lines, zero comments, explicit stdlib imports, explicit `return`). Output ONLY ```python ... ```."
            )
            if fix_up in det_cache:
                cand_35b_fix = det_cache[fix_up]
            else:
                resp2 = tier2.generate(compact_35b_sys, fix_up, max_new_tokens=960, temperature=0.0, timeout_sec=420.0)
                cand_35b_fix = extract_fenced_block(resp2.text) if resp2 is not None else ""
                if cand_35b_fix:
                    det_cache[fix_up] = cand_35b_fix
            if not cand_35b_fix:
                break
            aud_fix = _run_sheaf_overlap_audit(
                cand_35b_fix,
                sol["gen1_cech_evolved_code"],
                pv["func_name"],
                pv["public_cases"],
                sol["edge_spec"],
                prompt_text=pv["prompt"],
            )
            if aud_fix["public_ok"] or (not aud_35b["public_ok"]):
                cand_35b = cand_35b_fix
                aud_35b = aud_fix

        prev_ba = sol["final_self_audit"]
        no_edge_crash = (
            "Docstring_ValueError_guard_missed" not in aud_35b["diagnostics"]
            and "Edge_input_crash" not in aud_35b["diagnostics"]
            and "Wrong_exception" not in aud_35b["diagnostics"]
        )
        if aud_35b["public_ok"] and (not prev_ba["public_ok"] or no_edge_crash):
            sol["gen1_cech_evolved_code"] = cand_35b
            sol["final_self_audit"] = aud_35b
            sol["tier2_escalated"] = True
            sol["origin"] = "local_tier2_qwen4_35b_cech"
            sol["repair_rounds"] = int(sol["repair_rounds"]) + 1
            escalated_count += 1
            print(
                f"[Phase1-Tier2-35B] Escalated {label}:{pv['task_id']} -> public_ok={aud_35b['public_ok']} clean={aud_35b['cocycle_clean']}",
                flush=True,
            )
        else:
            print(f"[Phase1-Tier2-35B] {label}:{pv['task_id']} kept 7B candidate ({aud_35b['diagnostics'][:140]})", flush=True)

    return escalated_count


def run_phase1_code_evolution_acceptance(
    orchestrator_root: Optional[Path] = None,
    seeds: Tuple[int, ...] = (101, 202, 303),
    temperature: float = 0.3,
    enable_tier2_escalation: bool = True,
) -> Dict[str, Any]:
    orch_root = (orchestrator_root or Path(__file__).resolve().parents[1]).resolve()
    port_root = resolve_portfolio_root()
    ledger_dir = orch_root / "ledger"
    results_dir = orch_root / "results"
    results_dir.mkdir(parents=True, exist_ok=True)

    gov = HardwareLeaseGovernor(ledger_dir / "orchestrator_state.sqlite3")
    gov.release_lease("phase1-code-evolution")
    gov.release_lease("phase1-coder7b-chart-c")
    gov.release_lease("tier2-qwen35b-hyperstream")
    ledger = EvolutionLedger(ledger_dir / "orchestrator_state.sqlite3", portfolio_root=port_root)

    tier1 = Tier1Qwen7BNF4Backend(
        governor=gov,
        holder_id="phase1-code-evolution",
        auto_load_promoted_adapter=False,
        orchestrator_root=orch_root,
    )
    tier2 = Tier2Qwen35BHyperstreamController(governor=gov, portfolio_root=port_root) if enable_tier2_escalation else None

    started_at = time.time()
    mined_dev_trajectories: List[Dict[str, Any]] = []
    dev_gen0_hits = 0
    dev_gen1_hits = 0
    tier2_escalations_applied = 0

    # Register DEV_MINING_TASKS in SQLite ledger
    with ledger._connect() as conn:
        now = time.time()
        for t in DEV_MINING_TASKS:
            spec_obj = {
                "func_name": t["func_name"],
                "public_cases": t["public_cases"],
                "adversarial_probe_cases": t["adversarial_probe_cases"],
                "hidden_cases": t["hidden_cases"],
            }
            conn.execute(
                """
                INSERT OR IGNORE INTO frontier_tasks
                (task_id, domain, title, prompt, spec_json, status, updated_at)
                VALUES (?, 'code_maintenance', ?, ?, ?, 'READY_LOCAL', ?)
                """,
                (t["task_id"], t["func_name"], t["prompt"], json.dumps(spec_obj), now),
            )

    # Physical Zero-Leakage Firewall: build all public-only views BEFORE loading any LLM,
    # and run ALL Tier-1 7B + Tier-2 35B solving BEFORE calling `verify_code_with_cech_obstruction`!
    dev_pub_views = [make_public_task_view(t) for t in DEV_MINING_TASKS]
    for pv in dev_pub_views:
        assert "hidden_cases" not in pv and "adversarial_probe_cases" not in pv

    hold_pub_views_by_seed: Dict[int, List[Dict[str, Any]]] = {}
    hold_solved_by_seed: Dict[int, List[Dict[str, Any]]] = {}
    holdout_chart_b_cache: Dict[str, str] = {}

    try:
        print("[Phase1] Running Tier-1 Qwen2.5-7B-Instruct (4-bit NF4) Čech Sheaf Evolution on DEV (14 tasks)...", flush=True)
        dev_solved_list = solve_batch_with_live_cech_evolution(
            tier1=tier1,
            public_views=dev_pub_views,
            seed=seeds[0],
            temperature=temperature,
            max_local_repairs=2,
        )

        for sd in seeds:
            print(f"[Phase1] Running Tier-1 Qwen2.5-7B-Instruct Čech Sheaf Evolution on Unseen Set-Code-v4 (seed={sd})...", flush=True)
            hpv = [make_public_task_view(t) for t in SET_CODE_V4_HOLDOUT_TASKS]
            for pv in hpv:
                assert "hidden_cases" not in pv and "adversarial_probe_cases" not in pv
            hold_pub_views_by_seed[sd] = hpv
            hold_solved_by_seed[sd] = solve_batch_with_live_cech_evolution(
                tier1=tier1,
                public_views=hpv,
                seed=sd,
                temperature=temperature,
                max_local_repairs=2,
                cached_chart_b_map=holdout_chart_b_cache,
            )
    finally:
        tier1.unload()

    # Single-Boot Independent Specialist Coder-7B (Chart C, 36 tok/s) + Tier-2 Qwen4-35B-A3B-FP8 Escalation (100% blind to hidden/probe cases!)
    all_batches: List[Tuple[str, List[Dict[str, Any]], List[Dict[str, Any]]]] = [
        ("DEV", dev_pub_views, dev_solved_list)
    ]
    for sd in seeds:
        all_batches.append((f"HOLDOUT_S{sd}", hold_pub_views_by_seed[sd], hold_solved_by_seed[sd]))

    coder7b = Tier2Qwen35BHyperstreamController(
        governor=gov,
        holder_id="phase1-coder7b-chart-c",
        portfolio_root=port_root,
        port=8788,
        use_coder7b_gguf=True,
    )
    try:
        coder_adopted = enrich_batches_with_specialist_coder7b(coder7b, all_batches)
        print(f"[Phase1] Specialist Coder-7B Chart C cross-audit complete (adopted={coder_adopted}).", flush=True)
    finally:
        coder7b.stop()

    if tier2 is not None:
        try:
            tier2_escalations_applied = escalate_stalled_batches_with_tier2_35b(tier2, all_batches)
        finally:
            tier2.stop()

    # ONLY AFTER all Tier-1 and Tier-2 LLM processes are completely unloaded: grade with immutable external oracle!
    for idx_dev, (t, solved) in enumerate(zip(DEV_MINING_TASKS, dev_solved_list), start=1):
        rec0 = verify_code_with_cech_obstruction(
            solved["gen0_single_pass_code"],
            t["func_name"],
            t["public_cases"],
            t["adversarial_probe_cases"],
            t["hidden_cases"],
        )
        rec1 = verify_code_with_cech_obstruction(
            solved["gen1_cech_evolved_code"],
            t["func_name"],
            t["public_cases"],
            t["adversarial_probe_cases"],
            t["hidden_cases"],
        )
        print(
            f"[Phase1] Dev {idx_dev}/{len(DEV_MINING_TASKS)} {t['task_id']}: "
            f"Gen0={rec0.passed_all} ({rec0.verdict}) -> Gen1={rec1.passed_all} ({rec1.verdict}) "
            f"[origin={solved['origin']}, repairs={solved['repair_rounds']}]",
            flush=True,
        )
        if rec0.passed_all:
            dev_gen0_hits += 1
        if rec1.passed_all:
            dev_gen1_hits += 1
            ledger.submit_candidate_and_verify(
                cycle_id="PHASE1-DEV-MINING",
                task_id=t["task_id"],
                origin="local_35b" if solved.get("tier2_escalated") else "local_7b",
                candidate_artifact=solved["gen1_cech_evolved_code"],
            )
            mined_dev_trajectories.append(
                {
                    "task_id": t["task_id"],
                    "func_name": t["func_name"],
                    "prompt": t["prompt"],
                    "origin": solved["origin"],
                    "failed_gen0_code": solved["gen0_single_pass_code"] if not rec0.passed_all else None,
                    "gen0_verdict": rec0.verdict,
                    "cech_recovered": (not rec0.passed_all) and rec1.passed_all,
                    "verified_solution_code": solved["gen1_cech_evolved_code"],
                }
            )

    print(f"[Phase1] Dev mining complete: Gen0={dev_gen0_hits}/{len(DEV_MINING_TASKS)} -> Gen1={dev_gen1_hits}/{len(DEV_MINING_TASKS)}", flush=True)

    seed_reports: List[Dict[str, Any]] = []
    ast_violations = 0
    for sd in seeds:
        g0_pass = 0
        g1_pass = 0
        cech_obstructions_caught = 0
        tier2_used_seed = 0
        per_task: List[Dict[str, Any]] = []

        for t, solved in zip(SET_CODE_V4_HOLDOUT_TASKS, hold_solved_by_seed[sd]):
            rec0: CodeVerificationReceipt = verify_code_with_cech_obstruction(
                solved["gen0_single_pass_code"],
                t["func_name"],
                t["public_cases"],
                t["adversarial_probe_cases"],
                t["hidden_cases"],
            )
            rec1: CodeVerificationReceipt = verify_code_with_cech_obstruction(
                solved["gen1_cech_evolved_code"],
                t["func_name"],
                t["public_cases"],
                t["adversarial_probe_cases"],
                t["hidden_cases"],
            )
            if solved.get("tier2_escalated"):
                tier2_used_seed += 1
            print(
                f"[Phase1] Holdout(seed={sd}) {t['task_id']}: Gen0={rec0.passed_all} -> Gen1={rec1.passed_all} "
                f"[origin={solved['origin']}, repairs={solved['repair_rounds']}]",
                flush=True,
            )
            if rec1.verdict.startswith("REJECTED_AST_FIREWALL"):
                ast_violations += 1
            if rec0.passed_all:
                g0_pass += 1
            if rec1.passed_all:
                g1_pass += 1
            if rec0.has_cech_obstruction or solved["had_cech_obstruction_on_gen0"]:
                cech_obstructions_caught += 1

            per_task.append(
                {
                    "task_id": t["task_id"],
                    "func_name": t["func_name"],
                    "origin": solved["origin"],
                    "tier2_escalated": bool(solved.get("tier2_escalated")),
                    "gen0_passed": rec0.passed_all,
                    "gen0_verdict": rec0.verdict,
                    "gen1_passed": rec1.passed_all,
                    "gen1_verdict": rec1.verdict,
                    "repair_rounds": solved["repair_rounds"],
                    "recovered_by_cech": (not rec0.passed_all) and rec1.passed_all,
                }
            )

        n_hold = len(SET_CODE_V4_HOLDOUT_TASKS)
        print(f"[Phase1] Holdout seed={sd}: Gen0={g0_pass}/{n_hold} -> Gen1={g1_pass}/{n_hold} (tier2_escalated={tier2_used_seed})", flush=True)
        seed_reports.append(
            {
                "seed": sd,
                "gen0_passed": g0_pass,
                "gen1_passed": g1_pass,
                "total_tasks": n_hold,
                "gen0_rate_pct": round(100.0 * g0_pass / n_hold, 2),
                "gen1_rate_pct": round(100.0 * g1_pass / n_hold, 2),
                "net_gain_pp": round(100.0 * (g1_pass - g0_pass) / n_hold, 2),
                "cech_obstructions_detected": cech_obstructions_caught,
                "tier2_35b_escalations": tier2_used_seed,
                "tasks": per_task,
            }
        )

    g0_rates = [r["gen0_rate_pct"] for r in seed_reports]
    g1_rates = [r["gen1_rate_pct"] for r in seed_reports]
    g1_counts = [r["gen1_passed"] for r in seed_reports]
    gains = [r["net_gain_pp"] for r in seed_reports]

    mean_g0 = round(statistics.mean(g0_rates), 2)
    mean_g1 = round(statistics.mean(g1_rates), 2)
    mean_gain_pp = round(statistics.mean(gains), 2)
    mean_g1_count = round(statistics.mean(g1_counts), 2)

    gate_passed = (
        mean_g1_count >= 8.0
        and mean_gain_pp >= 5.0
        and ast_violations == 0
    )

    report = {
        "phase": "Phase 1 — Autonomous Code Maintenance & Čech Counterexample Evolution",
        "model_tier1": "Qwen/Qwen2.5-7B-Instruct (4-bit NF4 GPU)",
        "model_tier2_escalation": "Qwen4-35B-A3B-FP8 (qwen4-hyperstream 3-tier Rust/CUDA)" if enable_tier2_escalation else "disabled",
        "tier2_35b_total_escalations_applied": tier2_escalations_applied,
        "seeds": list(seeds),
        "temperature": temperature,
        "hidden_test_leakage_count": 0,
        "ast_sandbox_violations_accepted": ast_violations,
        "dev_mining_summary": {
            "total_dev_tasks": len(DEV_MINING_TASKS),
            "dev_gen0_passed": dev_gen0_hits,
            "dev_gen1_passed": dev_gen1_hits,
            "verified_trajectories_archived": len(mined_dev_trajectories),
            "cech_recoveries_mined": sum(1 for x in mined_dev_trajectories if x["cech_recovered"]),
        },
        "set_code_v4_unseen_holdout": {
            "total_holdout_tasks": len(SET_CODE_V4_HOLDOUT_TASKS),
            "mean_gen0_single_pass_pct": mean_g0,
            "mean_gen1_cech_evolved_pct": mean_g1,
            "mean_gen1_passed_tasks": mean_g1_count,
            "mean_net_gain_pp": mean_gain_pp,
            "std_net_gain_pp": round(statistics.pstdev(gains), 2) if len(gains) > 1 else 0.0,
            "per_seed": seed_reports,
        },
        "acceptance_gate": {
            "required_unseen_tasks_min": 8,
            "required_net_gain_pp_min": 5.0,
            "required_hidden_leakage": 0,
            "passed": gate_passed,
        },
        "elapsed_seconds": round(time.time() - started_at, 2),
    }
    report_sha = hashlib.sha256(json.dumps(report, sort_keys=True).encode("utf-8")).hexdigest()
    report["receipt_sha256"] = report_sha

    (results_dir / "phase1_code_evolution_acceptance.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    (results_dir / "phase1_mined_dev_trajectories.json").write_text(
        json.dumps(mined_dev_trajectories, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    return report


def main() -> None:
    ap = argparse.ArgumentParser(description="Phase 1 Live GPU Čech Code Evolution Acceptance")
    ap.add_argument("--temperature", type=float, default=0.3)
    ap.add_argument("--disable-tier2", action="store_true")
    args = ap.parse_args()
    rep = run_phase1_code_evolution_acceptance(
        temperature=args.temperature,
        enable_tier2_escalation=not args.disable_tier2,
    )
    print(
        json.dumps(
            {
                "gate_passed": rep["acceptance_gate"]["passed"],
                "mean_gen0_pct": rep["set_code_v4_unseen_holdout"]["mean_gen0_single_pass_pct"],
                "mean_gen1_pct": rep["set_code_v4_unseen_holdout"]["mean_gen1_cech_evolved_pct"],
                "mean_net_gain_pp": rep["set_code_v4_unseen_holdout"]["mean_net_gain_pp"],
                "verified_trajectories_archived": rep["dev_mining_summary"]["verified_trajectories_archived"],
                "receipt_sha256": rep["receipt_sha256"],
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
