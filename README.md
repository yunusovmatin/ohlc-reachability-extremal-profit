# Exact OHLC Reachability and Extremal Profit for a Multi-Entry Trailing-Stop Controller

**Matin Yunusov** · Independent researcher · Independent research preprint, **v1.0** · [Manuscript PDF](paper/PAPER.pdf)

Correspondence: [matin.yunusov@protonmail.com](mailto:matin.yunusov@protonmail.com).

## Abstract

OHLC bars give the open, high, low and close, but leave the intervening tick order unknown. For a fixed-entry, fixed-distance trailing-stop controller that rearms after losing exits, this work studies which terminal profits are attainable across gapless integer OHLC bars. Exact realised-profit membership at the disabled terminal after exactly K entries is NP-complete. The marked-profit extrema, the extrema conditional on that terminal, and its unreachability are computable in deterministic polynomial time, even with K encoded in binary. The reduction rounds running peaks to a critical set of O(N) values while retaining attaining extremal executions. It then uses a polynomial-size weighted graph and standard tropical matrix powering.

## Model and results

Price paths are finite integer unit-step walks matching each bar's endpoints and extremes. A touch at the entry level opens a trade, an active trade tests its stop before updating the peak, and only a strictly losing exit permits re-entry. Fills are deterministic, with zero costs and no interbar gaps. The two objectives are marked profit across all modes and realised profit conditional on the terminal D_K.

- **Exact support.** For fixed K an explicit rectangular construction uses O_K(N^K) arithmetic work, with a matching N-exponent lower bound for explicitly connected pieces. A counted certificate has at most sixteen instructions per candle, even for binary K.
- **Membership versus extrema.** Checking whether an arbitrary exact profit can occur is different from finding the endpoint values of the attainable set. The critical-peak graph may omit interior profits. It preserves the extrema and supports attaining witnesses.
- **Complexity.** With A=N+1, κ=ceil(log₂(K+1)), and Λ=b+κ+ceil(log₂ A) for input width bound b, the algorithm uses O(A⁶κ) arithmetic operations and O(A⁶κΛ²) bit operations in the declared indexed RAM. The graph has V=O(A²) vertices. Each collection of optimising witnesses uses O(V²κ) shared nodes.

### Worked example

Take one bar (O,H,L,C)=(2,5,0,2), entry E=3, distance d=3 and quota K=1. Interpret each arrow as monotone unit-tick interpolation.

| Waypoints | Exit | Realised profit |
|---|---|---|
| 2 → 3 → 0 → 5 → 2 | The first peak is 3, so the stop fires at 0 | −3 |
| 2 → 5 → 2 → 0 → 2 | The first peak is 5, so the stop fires at 2 | −1 |

Both paths realise the same OHLC bar and both end disabled. A third feasible realised profit is −2. The direct tick regression checks that the complete D_1 support is {−3,−2,−1}, and the weighted algorithm returns endpoints −3 and −1.

## Reproduce

Use Lean 4.24.0 with Lake, and Python 3.11+ with its standard library. Use an installed TeX distribution to rebuild the PDF. From this directory:

```text
python -B -m unittest discover -s tests -v
python -B experiments/run_all.py --output numerical-replay.json
cd lean
lake clean
lake --no-cache build ReleaseAudit
lake env lean -s 131072 ReleaseAudit.lean
```

See [reproducibility instructions](REPRODUCIBILITY.md) for complete commands, expected counts, the manuscript build and the axiom audit.

## Contents and scope

| Path | Contents |
|---|---|
| [paper](paper/) | Version 1.0 PDF, LaTeX and bibliography |
| [lean](lean/) | Pinned import closure and proof audit for the published formal claims |
| [experiments](experiments/) | Tick oracles, symbolic comparisons and fixed experiment cases |
| [tests](tests/) | Executable regression for the worked example |
| [results](results/) | Reference counts and locally verified outputs |

[Formal verification](FORMAL_VERIFICATION.md) identifies the checked Lean declarations and their assumptions. The classification of NP-completeness and the indexed-RAM bit bound are mathematical proofs in the paper. The complete machine execution remains unverified. The work concerns attainable paths under the stated assumptions. See [limitations](LIMITATIONS.md).

## Citation and licensing

Yunusov, M. (2026). *Exact OHLC Reachability and Extremal Profit for a Multi-Entry Trailing-Stop Controller* (Version 1.0) [Preprint]. Zenodo. [10.5281/zenodo.24632131](https://doi.org/10.5281/zenodo.24632131).

Version 1.0 was published on Zenodo on 28 November 2026. The [Zenodo record](https://zenodo.org/records/24632131) contains the preprint and reproducibility archive. Use the version DOI above for this release or the [all-versions DOI](https://doi.org/10.5281/zenodo.24632130) to find the available versions. See [CITATION.cff](CITATION.cff) and the [GitHub v1.0 release](https://github.com/yunusovmatin/ohlc-reachability-extremal-profit/releases/tag/v1.0).

The paper discloses substantial AI assistance in research, proofs, code and writing. See the [license notice](LICENSE.md) for the MIT software and CC BY 4.0 scholarly text scopes.
