# Errata and deviations

The reference is [Hexagon 2612.02621v1](https://hexagonmath.org/2612.02621v1), using its proposition numbers and PDF pages. We count each difference in scope or formulation once. We reserve “erratum” for a confirmed error in the paper. No such error is identified in Propositions 1 or 4. In the [recorded audit](../evidence/axioms.txt), both `SandpileIntegration.density_theorem` and `SandpileIntegration.ae_local_density_without_ball` use only `propext`, `Classical.choice` and `Quot.sound`.

| Source | Errata | Deviations |
| --- | ---: | ---: |
| Hexagon 2612.02621v1 | 0 | 2 |

## Explicit Density Bounds for a Single-Source Sandpile on the Infinite Percolation Cluster

### Errata

None identified.

### Deviations

1. **Page 2, Proposition 1.** The paper writes the density per cluster vertex as the density per unit volume divided by the probability of belonging to the infinite cluster. In Lean, [`RecordConstants`](../lean/UniqueConstants.lean) pairs the homogenized diffusivity with the density per unit volume and requires the limiting laws for completed firing histories. [`density_theorem`](../lean/DensityFinal.lean) proves that a unique pair exists for the stated parameter range, then bounds its second component divided by the same probability. Readers do not have to supply those constants. The degree estimates and the expansion are separate theorems in that file.
2. **Page 8, Proposition 4.** The paper uses closed, positive-volume cubes with rational vertices away from the origin. [`ae_local_density_without_ball`](../lean/FreeLocal.lean) proves the finite-window inequality for all axis-parallel boxes of positive side lengths with real endpoints that avoid the origin. Its last implication still tests the vanishing condition on rational cubes. The larger family of boxes contains all the windows in the paper.

## Proof route

The finite proofs in [PortAttachments](../lean/PortAttachments.lean) compare stable heights and follow the legal firing order. [DensityBounds](../lean/DensityBounds.lean) combines the grain and attachment counts in a common window. For Proposition 1, the [upstream ball theorem](https://github.com/nitromannitol/Sandpile-Percolation-Ball/blob/bdd562e88db5bf18f57a774aa02834962936cec7/SandpilePercolationBall/Main/Theorem.lean) and interior toppling estimates justify the choice of a window inside the ball. For Proposition 4, [FreeLocal](../lean/FreeLocal.lean) starts with weak convergence along a subsequence and does not assume the limit has the shape of a ball. [LocalProposition](../lean/LocalProposition.lean) contains a separate argument in the setting of the ball theorem.

## Scope of verification

The retained evidence concerns the 161 extension modules and an axiom check for the upstream theorem. The upstream library and Mathlib are dependencies. Their internal declarations were outside this extension replay. The finite graph examples and figure generation are checked separately in [check.py](../check.py). The limiting value of the density itself as the bond probability approaches one remains open in this work.

## Reference copy

The SHA-256 digest of the submitted TeX file for v1 is `abf51dc710d31a60f5ca3c0baf396cb97c0680f01d703de95d4abfe59107ea4e`. Page numbers here refer to that version. A reformatted reading edition may paginate differently.
