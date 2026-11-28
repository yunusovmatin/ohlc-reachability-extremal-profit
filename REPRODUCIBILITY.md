# Reproducibility

## Pin and build

Install Lean via [elan](https://github.com/leanprover/elan) or obtain the [Lean 4.24.0 release](https://github.com/leanprover/lean4/releases/tag/v4.24.0). Put Lean and Lake on PATH. From lean/ run:

```text
lean --version
lake clean
lake --no-cache build ReleaseAudit
lake env lean -s 131072 ReleaseAudit.lean
```

Expected Lean version: 4.24.0. Expect the ReleaseAudit build to finish with exit 0. The last command prints the 17 audited declarations, each with no axioms or a subset of Classical.choice, Quot.sound and propext. Compare that output with results/LEAN_AXIOMS.txt. The larger modules require several minutes on a cold build. Per-process Lean stack size is raised by the Lake configuration. The root-level build does not fetch mathlib or another package dependency.

## Numerical replay

From the repository root, run these on Python 3.11 or newer. The release was checked on Python 3.14.3. Use the standard library and keep assertions enabled.

```text
python -B -m unittest discover -s tests -v
python -B experiments/run_all.py --output numerical-replay.json
```

Expect two worked-example tests and a final **PASS** for the fixed rectangle, hardness, certificate, extremal, rounding and admissibility suites. The runner copies inputs into a temporary directory and compares the deterministic result counts. All inputs are synthetic. The experiment adapters redirect writes and omit preservation checks of superseded manuscript copies. Test cases and mathematical algorithms are retained. The two-entry oracle appears as an actual dependency of the inherited comparison. The rounding script imports a byte-identical copy of its original extremal comparator.

| Replayed evidence | Expected coverage |
|---|---:|
| Two-entry and multi-entry support suites | 10,717 and 10,396 cases |
| Increasing-high family in the frozen suite | 448 cases and 7,392 membership checks |
| Separate direct-tick family and composed reductions | 364 and 79, including 20 no instances |
| Counted-certificate suite | 327 instances and 12,804 full certificates |
| Extremal-profit suite | 1,242 cases and 2,990 checked DAGs |
| Critical-rounding suite | 25 fixtures and 50 rounded executions |
| OHLC admissibility grid | 625 quadruples |

The longest rounding fixture exceeds the predetermined dense-matrix cap. It still checks complete tick closure and reconstructed rounding. Large-quota comparisons use compact descriptions or analytic expectations where expansion is impractical. The public results include no unreplicated reviewer test counts. Finite experiments can detect counterexamples and implementation discrepancies. The universal claims rest on proofs.

## Paper

From paper/ run `tectonic --keep-logs --keep-intermediates PAPER.tex`, or use LaTeX with BibTeX and the packages in the preamble. A matching PAPER.bbl is included. Ordinary LaTeX users can run `pdflatex -interaction=nonstopmode -halt-on-error PAPER.tex`, then `bibtex PAPER` and two further pdfLaTeX runs. Use an up-to-date writable TeX resource cache for Tectonic. Build intermediates and proof caches should remain local. The PDF included in this release was built using Tectonic. The extracted four-file manuscript source also passed a local pdfLaTeX preflight with TeX Live 2023.

The approved metadata revision preserves the Lean, Python and results files byte for byte. Mathematical tests and Lean checks reported here were run for the preceding release candidate. The approved revision rebuilt the paper and revalidated package contents.
