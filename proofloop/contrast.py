"""Finite, foreground counterexample-driven predicate repair for GN50.

The fast predicate is a conjunction over symbols. The independent oracle
is the literal three-shift witness test. No network, code execution, or
submission rights. A smaller finite error is never a theorem verdict.
"""
from hashlib import sha256
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
import sys

TARGET = "L-goldbach-gn50-two-stage-hyperarcs"
SHA = "c49e8b7dfff1cf237ea7cb909913121741aafc1ab5a531d915665a6163e88dd8"
SYMBOLS = "ijr0"
TRAIN = (1048822, 1048576, 1049216)
HOLD = (1048832, 1048960, 1049218, 1114110, 1572864, 2097150)


def bind(task):
    raw = task["statement"].encode()
    if (task["id"], task["statement_sha256"], sha256(raw).hexdigest()) != (TARGET, SHA, SHA):
        raise ValueError("changed task or unverified statement")
    return SHA


def sieve(n):
    a = bytearray(b"\x01") * (n + 1)
    a[:2] = b"\x00\x00"
    for p in range(2, isqrt(n) + 1):
        if a[p]:
            a[p*p::p] = bytes((n - p*p)//p + 1)
    return a


def prime_by_division(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def witness(n, p, i, j, r):
    return (5 <= p < 2**19 and p//2 % 16 == r and
            all(map(prime_by_division, [p, n + 6*i - p, n + 6*j - p, n + 6*r - p])))


def cases(n, primes):
    if not 2**20 <= n < 2**21 or n % 2:
        raise ValueError("out of the verified scale")
    # Generate real positive and negative examples independently of the suspect filter.
    count = [0] * 16
    for p in range(5, 2**19, 2):
        if not primes[p]:
            continue
        r = p//2 % 16
        if count[r] >= 5:
            continue
        offsets = [i for i in range(1, 16) if i != r and primes[n + 6*i - p]]
        if len(offsets) < 2:
            continue
        i, j = offsets[:2]
        yield n, p, i, j, r
        miss = next((u for u in range(1, 16) if u not in (i, j, r) and
                     not primes[n + 6*u - p]), None)
        if miss is not None:
            yield n, p, miss, j, r
            yield n, p, i, miss, r
        count[r] += 1
    if min(count) < 5:
        raise ValueError("insufficient witness coverage")


def accept(rule, case, primes):
    n, p, i, j, r = case
    shift = dict(i=i, j=j, r=r, **{"0": 0})
    return all(primes[n + 6*shift[c] - p] for c in rule)


def learn(seed, stream, primes):
    if set(seed) - set(SYMBOLS) or len(seed) != len(set(seed)):
        raise ValueError("unknown or duplicate clause")
    pool = ["".join(sub) for size in range(5) for sub in combinations(SYMBOLS, size)]
    rule, events, checks = seed, [], 0
    for case in stream:
        checks += 1
        truth = witness(*case)
        if accept(rule, case, primes) == truth:
            # Even passing examples constrain future repairs.
            pool = [r for r in pool if accept(r, case, primes) == truth]
            continue
        before = len(pool)
        pool = [r for r in pool if accept(r, case, primes) == truth]
        if not pool:
            raise ValueError("representation exhausted")
        new = min(pool, key=lambda r: (len(set(rule) ^ set(r)), len(r), r))
        if len(pool) >= before:
            raise AssertionError("no information gain")
        events.append(dict(case=case, expected=truth, old=rule, new=new,
                           eliminated=before-len(pool), remaining=len(pool)))
        rule = new
    if len(pool) != 1 or set(rule) != set(pool[0]):
        raise ValueError("insufficient evidence for unique repair")
    return pool[0], events, checks


def replay(n, rule, primes):
    # Record all ordered (i,j,r) with distinct indices. Compare whole sets,
    # since two different witness tables may have the same minimum.
    table = [0] * 4096
    for p in range(5, 2**19, 2):
        if not primes[p]:
            continue
        r = p//2 % 16
        if "0" in rule and not primes[n-p]:
            continue
        if "r" in rule and not primes[n+6*r-p]:
            continue
        shifts = [u for u in range(16) if u != r and primes[n+6*u-p]]
        for i in shifts if "i" in rule else range(16):
            for j in shifts if "j" in rule else range(16):
                if r != i and i != j and j != r:
                    table[r*256 + i*16+j] = p
    return table


def counts(table):
    return {(i,j,r): sum(bool(table[t*256+i*16+j] and table[r*256+i*16+t])
                         for t in range(16) if t not in (i,j,r))
            for i in range(16) for j in range(16) for r in range(16)
            if i != j and i != r and j != r}


def experiment(task, out, seed="ijr0"):
    out = Path(out)
    out.mkdir(exist_ok=True, parents=True)
    key = sha256(json.dumps([bind(task), seed, sha256(Path(__file__).read_bytes()).hexdigest()],
                            sort_keys=True).encode()).hexdigest()
    dest = out / (key + ".json")
    if dest.exists():
        return "duplicate", json.loads(dest.read_text(encoding="utf8"))
    p = sieve(2**21 + 96)
    rule, events, checks = learn(seed, (c for n in TRAIN for c in cases(n, p)), p)
    held = [(c, witness(*c)) for n in HOLD for c in cases(n, p)]
    misses = {r: sum(accept(r, c, p) != ans for c, ans in held) for r in [seed, rule]}
    if not held or misses[rule] or (seed != rule and misses[seed] <= misses[rule]):
        raise ValueError("holdout did not validate the change")
    tables = []
    for n in (*TRAIN,*HOLD):
        old = counts(replay(n, seed, p))
        table = replay(n, rule, p)
        for k, val in enumerate(table):
            if val and not witness(n, val, (k//16)%16, k%16, k//256):
                raise ValueError("invalid witness")
        fixed = counts(table)
        tables.append(dict(n=n, old_min=min(old.values()), new_min=min(fixed.values()),
                           old_flags=sum(x < 8 for x in old.values()),
                           new_flags=sum(x < 8 for x in fixed.values()),
                           changed=sum(old[k] != fixed[k] for k in old)))
    report = dict(event_id=key, task=TARGET, statement_hash=SHA, seed=seed, rule=rule,
                  events=events, training_checks=checks, diagnostic_checks=len(held),
                  diagnostic_errors=misses, tables=tables, verdict="finite_only",
                  next_action="independent_review" if any(t["new_flags"] for t in tables)
                  else "stop_no_candidate")
    with dest.open("x", encoding="utf8") as f:
        json.dump(report, f, indent=2)
    return "new", report


if __name__ == "__main__":
    task = json.loads(Path(sys.argv[1]).read_text(encoding="utf8"))
    state, result = experiment(task, *sys.argv[2:])
    print(state, result["rule"], result["diagnostic_errors"], result["next_action"])
