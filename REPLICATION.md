# Independent Clean-Machine Replication Guide (`REPLICATION.md`)

**Author:** Alexander Stephen Donahue (`ORCID 0009-0006-8168-9648`, Independent Researcher, Spokane, Washington, USA)

Every theorem, axiom audit, exact arithmetic cross-check, negative kernel tamper test, SHA-256 checksum, and LaTeX PDF build in this repository is 100% reproducible on a clean machine with zero Mathlib download required.

## Prerequisites

- **Lean 4 toolchain manager (`elan`):** installs the exact pinned `leanprover/lean4:v4.36.0` specified in `lean-toolchain`.
- **Python 3.9+:** standard library only (`ast`, `fractions`, `itertools`, `pathlib`, `subprocess`, `tempfile`) — zero third-party `pip` packages required.
- **Tectonic** (optional, to recompile the AMS-LaTeX monograph): `tectonic -X compile paper/main.tex --outdir paper/build`.

## Step-by-Step Verification

```bash
# 1. Clone the repository
git clone https://github.com/0thernes/erdos-142-containers-beck-sabatini-supersat-and-entropic-u3.git
cd erdos-142-containers-beck-sabatini-supersat-and-entropic-u3

# 2. Build all Lean 4.36.0 targets (zero Mathlib, autoImplicit=false, warningAsError=true)
lake build FrontierSplit Challenge Solution VerifyAxioms

# 3. Independent fresh kernel replay via leanchecker
lake env leanchecker --fresh FrontierSplit
lake env leanchecker --fresh Solution

# 4. Verify #print axioms matches audit_artifacts/verify_axioms_output.txt and README.md verbatim
#    and depends strictly on [propext, Classical.choice, Quot.sound]
python3 scripts/check_readme_axioms.py

# 5. Run the AST-audited zero-float Python oracle (255 exact checks) + live negative Lean tamper test
python3 scripts/verify_frontier_split.py

# 6. Verify SHA-256 manifest integrity
sha256sum -c CHECKSUMS.sha256

# 7. (Optional) Verify DigiCert RFC 3161 timestamp token (requires openssl)
openssl ts -verify -in CHECKSUMS.sha256.tsr -data CHECKSUMS.sha256 -CAfile /etc/ssl/certs/ca-certificates.crt
```

## Expected Output Summary

- `lake build FrontierSplit Challenge Solution VerifyAxioms`: 27 jobs built, 0 errors, 0 warnings, 0 `sorry`, 0 `native_decide`.
- `lake env leanchecker --fresh FrontierSplit` & `Solution`: exit code `0`.
- `python3 scripts/check_readme_axioms.py`: `AXIOM AUDIT PASS: 69 declarations verified (8 zero-Classical.choice), 0 forbidden axioms, live==artifact, MATCHES README VERBATIM.`
- `python3 scripts/verify_frontier_split.py`: `ALL 255 EXACT CHECKS PASSED (ZERO FLOATS).` including live rejection of a deliberately false theorem by the active Lean 4.36.0 kernel.
- `sha256sum -c CHECKSUMS.sha256`: every tracked artifact reports `OK`.
