# Formal verification

The artifact pins Lean **4.24.0**. The Lake manifest has zero external Lean dependencies. Installation supplies Lean, Lake, Init and the standard library. Inherited project modules are the recursive import closure of the listed roots. Older-looking module names describe dependencies used by the existing proofs. The release retains those files byte-for-byte. It excludes abandoned programs and suspended flat-ROM experiments beyond this closure. The only new Lean file, ReleaseAudit.lean, imports and inspects existing declarations.

| Claim | Lean declaration | Scope |
|---|---|---|
| Simultaneous critical peaks | `Ohlc.lemma_9_1` | Given a detailed execution, constructs floor and ceiling executions with correlated peaks, ordered stops, counts, exit classification, and profit bounds. |
| Weighted abstraction | `Ohlc.Weighted.lemma_9_2` | Under the stated gapless premise, physical graph-walk soundness, rounded completeness, exact objective extrema/absence, and finite graph structure. |
| Exact resource evaluation | `Ohlc.Bridge.corrected_bridge` | Min and max correspondence for the actual graph, including attainment when finite and exact absence. Parallel-edge optimisation can discard interior costs. |
| Counted arithmetic and numerical result | `Ohlc.Total.final_arithmetic_root` | For the measured evaluator, all four objective answers and conditional absence under gaplessness, plus the arithmetic-charge theorem. |
| Intermediate widths | `Ohlc.Bit.actual_matrix_stages` | Input width and prepared-matrix hypotheses of the checked matrix stages. |
| Shared witnesses | `Ohlc.WitnessFinish.complete_construction_root`, `Ohlc.WitnessFinish.constructed_physical` | Shared witness construction, encoded claims and physical attaining executions under gaplessness. |
| Codec and actual handoff | `Ohlc.WitnessCertificate.serialized_codec_root`, `Ohlc.Final93.actual_handoff` | Stored certificate round trip and checked handoff in the represented format. |
| Guarded verifier | `Ohlc.Gate5.complete_stored_guarded_root`, `Ohlc.Gate5.accepted_attaining_execution` | Physically backed fixed-width word arrays with actual extent checks, recomputation and acceptance soundness. Requires the stated input fitting and gaplessness for physical attainment. |
| Partial producer/verifier composition | `Ohlc.Final93.composed_values_and_recorded_bounds` | Combines these scoped facts with recorded producer charges. The whole executable bit-cost bridge remains open. |

ReleaseAudit runs `#print axioms` on these results and the preserved signed-profit, forged/truncated extent and arbitrary-candidate regressions. The allowed transitive axioms are `Classical.choice`, `Quot.sound` and `propext`. The per-root output is in results/LEAN_AXIOMS.txt. The NP-completeness theorem, conventional indexed-RAM bit-cost argument and arbitrary raw-bit verifier specification are in the paper. No complete end-to-end physical RAM proof is claimed.

The approved metadata revision retains the same Lean sources and recorded proof audit. Evidence from the preceding clean build is carried forward by SHA-256 identity.
