# Recorded release checks

- NUMERICAL_REPLAY.json records the actual fixed-suite numerical replay. Timing and workstation locations are excluded.
- LEAN_VERIFICATION.json records the exact clean-build toolchain, exit statuses and selected-root axiom results.
- LEAN_AXIOMS.txt contains the 17 printed axiom dependencies.
- LEAN_SOURCE_SHA256.json identifies the verbatim project modules in the Lean import closure.
- EXPERIMENT_SOURCE_PROVENANCE.json records the source hashes and the small replay-adapter changes. PAPER_CHECKS.json records numbering and source preservation checks.

THEOREM_TRACEABILITY.md maps the sixteen results to their mathematical and computational evidence and records the release source check.

Follow REPRODUCIBILITY.md from the repository root to regenerate the mathematical checks. The numerical experiments are finite tests. The indicated proof roots are kernel-checked under their own assumptions.
