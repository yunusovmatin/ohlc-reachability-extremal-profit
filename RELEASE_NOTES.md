# v1.0 — Exact OHLC reachability and extremal profit

**Matin Yunusov · Independent researcher**

This candidate packages an independent research preprint and its reproducibility artifact. The problem is to determine what a long-only, loss-rearming trailing-stop controller can realise when only gapless OHLC bars are observed.

- Exact realised-profit membership at terminal D_K is NP-complete.
- The global marked-profit extrema, realised-profit extrema conditional on D_K, and conditional unreachability are computable in deterministic polynomial time for an unrestricted binary quota.
- A controller-specific rounding proof reduces carried and stopped peaks to O(N) critical values. The polynomial-size weighted graph, standard tropical powering and shared witness DAGs give exact extrema and attaining executions.
- The Lean 4 artifact covers global rounding, graph correspondence, exact-resource optimisation, counted arithmetic and scoped witness, codec and guarded-verifier results.
- The Python experiments reproduce fixed tick-state, support, hardness, rounding and witness checks.

The model assumes unit ticks, gapless bars, deterministic touch fills and zero costs. The critical graph may omit interior profit values. The manuscript proves the indexed-RAM bit bound mathematically. The complete end-to-end machine execution remains open. The preprint discloses substantial AI assistance. Scientific priority remains provisional.
