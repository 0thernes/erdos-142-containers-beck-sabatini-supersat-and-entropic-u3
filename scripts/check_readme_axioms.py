#!/usr/bin/env python3
"""
Audit script verifying that:
  1. `lake env lean VerifyAxioms.lean` matches `audit_artifacts/verify_axioms_output.txt` verbatim.
  2. Every audited declaration depends strictly on a subset of
     `{propext, Classical.choice, Quot.sound}` with ZERO forbidden axioms
     (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or custom axioms).
  3. `README.md` embeds the exact verbatim axiom audit block without drift.

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
License: Apache-2.0
"""

import pathlib
import re
import subprocess
import sys

PERMITTED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler")


def parse_axiom_entries(text: str):
    """Parse Lean `#print axioms` output (handling multi-line wrapped bracket lists)."""
    # Join wrapped lines into one record per declaration
    records = []
    cur = []
    for raw in text.splitlines():
        line = raw.rstrip()
        if not line:
            continue
        if line.startswith("'"):
            if cur:
                records.append(" ".join(cur))
            cur = [line]
        else:
            cur.append(line.strip())
    if cur:
        records.append(" ".join(cur))

    parsed = []
    for rec in records:
        for bad in FORBIDDEN:
            if bad in rec:
                raise AssertionError(f"Forbidden axiom `{bad}` detected in: {rec}")
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", rec)
        if m_none:
            parsed.append((m_none.group(1), set()))
            continue
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", rec)
        if not m:
            raise AssertionError(f"Unrecognized #print axioms record: {rec}")
        name = m.group(1)
        axioms = {a.strip() for a in m.group(2).split(",") if a.strip()}
        extra = axioms - PERMITTED
        if extra:
            raise AssertionError(f"Unpermitted axioms {extra} in {name}: {rec}")
        parsed.append((name, axioms))
    return parsed


def main() -> int:
    repo_root = pathlib.Path(__file__).resolve().parent.parent
    art_path = repo_root / "audit_artifacts" / "verify_axioms_output.txt"
    readme_path = repo_root / "README.md"

    res = subprocess.run(
        ["lake", "env", "lean", "VerifyAxioms.lean"],
        cwd=repo_root,
        capture_output=True,
        text=True,
        check=True,
    )
    live_out = res.stdout.replace("\r\n", "\n").strip() + "\n"
    entries = parse_axiom_entries(live_out)
    if len(entries) < 60:
        raise AssertionError(f"Expected >= 60 audited declarations, got {len(entries)}")

    if not art_path.exists():
        raise AssertionError(f"Missing {art_path}")
    committed_out = art_path.read_text(encoding="utf-8").replace("\r\n", "\n").strip() + "\n"
    if live_out != committed_out:
        raise AssertionError("Drift detected between live VerifyAxioms.lean output and audit_artifacts/verify_axioms_output.txt")

    if readme_path.exists():
        readme = readme_path.read_text(encoding="utf-8").replace("\r\n", "\n")
        if committed_out.strip() not in readme:
            raise AssertionError("README.md does not contain the exact verbatim audit_artifacts/verify_axioms_output.txt block!")
        readme_status = "MATCHES README VERBATIM"
    else:
        readme_status = "README NOT YET WRITTEN (skip)"

    zero_choice = sum(1 for _, ax in entries if "Classical.choice" not in ax)
    print(f"AXIOM AUDIT PASS: {len(entries)} declarations verified ({zero_choice} zero-Classical.choice), "
          f"0 forbidden axioms, live==artifact, {readme_status}.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
