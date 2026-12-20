from dataclasses import replace
import tempfile
import unittest
from proofloop.review import AUTHOR, BLOB, FORK, HEAD, PARENT, PR, REPO, Review, record, snapshot


class ReviewTests(unittest.TestCase):
    def test_review_never_acts_on_green_alone(self):
        r = Review(HEAD,"open","success",False,"",False)
        self.assertEqual(r.decision(),"wait_for_merge")
        self.assertEqual(replace(r,check="pending").decision(),"wait_for_kernel")
        self.assertEqual(replace(r,check="failure").decision(),"inspect_rejection")
        self.assertEqual(replace(r,status="closed").decision(),"inspect_closed")
        self.assertEqual(replace(r,commit="other").decision(),"inspect_changed_commit")
        ready = replace(r,merged=True,on_main=BLOB,status="closed")
        self.assertEqual(replace(ready,on_main="").decision(),"wait_for_merge")
        self.assertEqual(replace(ready,on_main="other").decision(),"inspect_changed_parent")
        self.assertEqual(replace(ready,leaf_exists=True).decision(),"archive_existing_leaf")
        with tempfile.TemporaryDirectory() as out:
            self.assertEqual(record(r,out),"wait_for_merge")
            self.assertEqual(record(r,out),"duplicate")
            self.assertEqual(record(ready,out),"check_leaf_eligibility")

    def test_errors_are_not_absence(self):
        def offline(*args, **kw):
            raise TimeoutError
        with self.assertRaises(TimeoutError):
            snapshot(offline)

    def test_read_only_snapshot_ignores_fork_checks_and_old_runs(self):
        def check(repo, run, result):
            return dict(name="check", head_sha=HEAD, id=run, app=dict(slug="github-actions"),
                        html_url=f"https://github.com/{repo}/actions/runs/{run}",
                        status="completed", conclusion=result)

        checks = [check(FORK, 3, "success"), check(REPO, 1, "success"), check(REPO, 2, "failure")]
        rows = {
            f"pulls/{PR}": dict(user=dict(login=AUTHOR), state="open", merged=False, changed_files=1,
                               head=dict(sha=HEAD, repo=dict(full_name=FORK)),
                               base=dict(ref="main", repo=dict(full_name=REPO))),
            f"pulls/{PR}/files": [dict(filename=PARENT, sha=BLOB)],
            f"commits/{HEAD}/check-runs": dict(check_runs=checks),
            f"contents/{PARENT}?ref=main": None,
        }

        def fetch(path, missing_ok=False):
            return rows[path]

        self.assertEqual(snapshot(fetch).decision(), "inspect_rejection")
        checks[:] = checks[:1]
        self.assertEqual(snapshot(fetch).decision(), "wait_for_kernel")
        rows[f"pulls/{PR}/files"][0]["sha"] = "other"
        with self.assertRaises(ValueError):
            snapshot(fetch)
