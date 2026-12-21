"""Recovery after the frozen v28 interpreter hit its unchanged 18,000 tick limit on dimension 100.
Record missing controls separately. No imputation, replacement or alteration to the candidates.
"""

from unittest.mock import patch
from . import retention_transfer as study


def attempt(*args):
    try:
        return study_run(*args)
    except ValueError as err:
        if str(err) != "fuel":
            raise
        return ((None,),)


def summarize(rows):
    result = summarize_common(
        [{k: v for k, v in r.items() if k != "v28"} for r in rows]
    )
    done = [
        dict(learned=r["learned"], v28=r["v28"]) for r in rows if r["v28"] is not None
    ]
    result.update(
        v28_fuel_exhausted=len(rows) - len(done),
        v28_matched=summarize_common(done) if done else None,
    )
    return result


study_run = study.run_reduced
summarize_common = study.meanrow

if __name__ == "__main__":
    with patch.object(study, "run_reduced", attempt), patch.object(
        study, "meanrow", summarize
    ):
        study.generalize()
