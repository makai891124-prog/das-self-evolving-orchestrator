"""Run the second local specialist. Keep only a completed final answer."""

import sys, subprocess, json
from pathlib import Path
from hashlib import sha256
from . import __file__ as location
from ..condition_confirm import read, put, request

ROOT32 = Path(location).parent
LIVE = Path("../local-model-receipts/frames-v32")
FACTS = """448 comparisons changed after shifting the score origin with no change of ordering. On 480 new trials the repaired policy chose the same action every time, winning 223 vs losing 57 against its selected rivals. The chosen action beat a fixed alternative 155 to 89, but lost 15 to 181 after charging history acquisition."""
QUESTIONS = [
    "Invent a diagnostic condition for when two score reports convey the same evidence. Give one short test and one falsifier.",
    "Design a counterfactual intervention that reveals a misleading improvement claim. What evidence should disqualify it?",
    "Which comparisons should be made before paying for memory? Include one way to detect real gains and one negative control.",
]


def adviser(live=False):
    cache = {} if live else read(ROOT32 / "advice.json")
    if live:
        from orchestrator.agency_coder import lease, RUNTIME, ROOT, now

        a = read(Path("state/audit/remote32/assets.json"))["reasoner"]
        path = ROOT.parent / "models" / "sages" / a["file"]
        LIVE.mkdir(parents=True, exist_ok=True)
    for i, goal in enumerate(QUESTIONS):
        msg = (
            "<｜User｜>"
            + FACTS
            + " "
            + goal
            + " Finish with a very short final answer, at most 60 words.<｜Assistant｜><think>\n"
        )
        k = "critic" + str(i)
        ident = sha256(msg.encode()).hexdigest()
        if live:
            out = LIVE / (k + ".json")
            if not out.exists():
                args = [
                    str(RUNTIME / "llama-completion.exe"),
                    "-m",
                    str(path),
                    "-ngl",
                    "99",
                    "-c",
                    "4096",
                    "-n",
                    "1024",
                    "-p",
                    msg,
                    "--temp",
                    "0.45",
                    "--seed",
                    str(71190 + i),
                    "--no-escape",
                    "--no-display-prompt",
                    "--simple-io",
                    "--no-conversation",
                    "--offline",
                    "--no-warmup",
                    "--no-perf",
                    "--verbosity",
                    "0",
                    "--color",
                    "off",
                ]
                with lease():
                    r = subprocess.run(
                        args,
                        capture_output=True,
                        cwd=RUNTIME,
                        stdin=subprocess.DEVNULL,
                        timeout=170,
                        check=True,
                    )
                final = (
                    r.stdout.decode("utf8", "replace")
                    .partition("</think>")[2]
                    .strip()
                    .removesuffix("[end of text]")
                    .strip()
                )
                put(
                    out,
                    dict(
                        utc=now(),
                        digest=ident,
                        answer=final[:1300] if len(final) <= 1300 else "",
                    ),
                )
            cache[k] = read(out)
        if cache[k]["digest"] != ident:
            raise ValueError("critic request drift")
        print(k, len(cache[k]["answer"]), flush=True)
    put(ROOT32 / "advice.json", cache)


if __name__ == "__main__":
    adviser(len(sys.argv) > 1)
