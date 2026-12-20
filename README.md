# Explicit Density Bounds for a Single-Source Sandpile on the Infinite Percolation Cluster

[Single-column PDF](paper/main.pdf) · [LaTeX source](paper/main.tex) · [Original Hexagon record](https://hexagonmath.org/2612.02621v1)

Samuil Petkov · École normale supérieure, Université PSL

[Paper on Hexagon](https://hexagonmath.org/2612.02621v1) · [Main theorem](lean/DensityFinal.lean) · [Local theorem](lean/FreeLocal.lean) · [Verification record](evidence/README.md)

## The four-vertex square

Start with a pile of grains at one vertex of a lattice. Each bond is open independently with probability $p$. A vertex with $k$ open bonds topples when it has at least $k$ grains. It sends one grain along each of those bonds. When no vertex can topple, how many grains remain per vertex in the interior of the pile?

Imagine a square connected to the rest of the infinite cluster through just one corner. Call that corner the root. Place the source outside the square and suppose every vertex of the square has toppled. Each of the other three corners can hold one grain, but the three cannot all retain one after the pile settles. Their final heights in order around the square must be **1, 0, 1**.

Now attach a single extra vertex to the opposite corner by one bond. The new vertex ends empty, and the opposite corner now ends with two grains. The four nonroot vertices now hold four grains on just three internal edges. This time we improve the lower bound. The [four finite examples](checks/check.mjs) show how these two effects also occur in short ladders.

## From four examples to a density bound

Take dimension $d \ge 2$ and let $p$ lie strictly between the critical probability for an infinite cluster and one. Write $2m$ for the mean number of open bonds at a vertex of the infinite cluster. Write $\lambda$ for the limiting number of grains per cluster vertex in the interior.

Each internal edge contributes at least one grain once both endpoints have toppled. Stability leaves room for at most the degree minus one at each vertex. Averaging gives $m \le \lambda \le 2m-1$. The square and ladder patterns occur often enough to make both inequalities strict. Proposition 1 gives explicit improvements at each such $p$.

Proposition 4 asks what remains true when only a subsequence of the grain distributions converges. Its upper bound still holds almost everywhere. The lower estimate includes a correction for vertices that have never toppled. The correction vanishes wherever the lower limit of that proportion is zero in every rational cube away from the source.

| Where to start | What to look for |
| --- | --- |
| [Finite attachments](lean/PortAttachments.lean) | The four local certificates and the corresponding grain counts |
| [Definitions of the bounds](lean/PortDensity.lean) | The functions `lower` and `upper` in the sharper interval |
| [Proposition 1](lean/DensityFinal.lean) | `density_theorem`, `clusterHalfDegree_bounds` and `clusterHalfDegree_expansion` |
| [Endpoint behaviour](lean/DensityEndpoints.lean) | How the two improvements shrink as $p$ approaches one |
| [Proposition 4](lean/FreeLocal.lean) | `ae_local_density_without_ball` for any subsequential weak limit |

## Check the examples and the archived evidence

From the repository root, use Python 3.10 or later and Node.js 18 or later. Both scripts use only their standard libraries.

```sh
python -B check.py
```

This checks the Lean source hashes against the [previous verification](evidence/README.md), matches the recorded axiom reports, runs the four finite examples and regenerates the TeX for Figures 1 and 3. It takes no Lean installation. The finite examples alone can be run with `node checks/check.mjs`.

## Rebuild the Lean proofs

The proofs extend [Ahmed Bou-Rabee’s formalization of the ball theorem](https://github.com/nitromannitol/Sandpile-Percolation-Ball/tree/bdd562e88db5bf18f57a774aa02834962936cec7). The upstream project provides the probability space, the sandpile dynamics and the scaling theorem. Its Lake project pins Lean 4.35.0-rc2 and [Mathlib 0653561](https://github.com/leanprover-community/mathlib4/commit/065356127b1dc0016f66b7283ce0ce2c4055aa55).

Start at this repository's root with Git, Elan, Python 3 and a POSIX shell. The commands create a separate upstream checkout in a temporary directory. They build the dependencies and then compile the extension modules in a fresh directory. Set `SANDPILE_JOBS` to an integer greater than one for parallel compilation if memory allows.

```sh
proofs="$PWD/lean"
workspace="$(mktemp -d)"
git clone https://github.com/nitromannitol/Sandpile-Percolation-Ball.git "$workspace/ball"
cd "$workspace/ball"
git checkout --detach bdd562e88db5bf18f57a774aa02834962936cec7
lake exe cache get
lake build SandpilePercolationBall.Main.Theorem:olean \
  SandpilePercolationBall.Sandpile.Termination:olean \
  SandpilePercolationBall.Percolation.CriticalBound:olean
lake env python3 "$proofs/verify.py"
```

The [verifier](lean/verify.py) checks the source revisions and toolchain, compiles all 161 extension modules, audits the named declarations, and calls `leanchecker` to replay the modules. A successful full run ends with `Kernel replay completed for 161 extension modules`.

## Errata and deviations

[The record for Hexagon 2612.02621v1](docs/ERRATA-AND-DEVIATIONS.md) lists **0 errata and 2 deviations**. The first formal statement also identifies the pair of limiting constants. The second proves the window estimate for general boxes as well as the rational cubes used in the paper.

## Citation and rights

Samuil Petkov, *Explicit Density Bounds for a Single-Source Sandpile on the Infinite Percolation Cluster*, [Hexagon 2612.02621v1](https://hexagonmath.org/2612.02621v1) (2026). See [CITATION.cff](CITATION.cff). The paper credits AI assistance with the arguments, finite checks and writing.

The paper was released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This repository grants no additional licence for the proof files or programs. The separately downloaded dependencies retain their own licences.


## Reading copy

The [reading copy](paper/main.pdf) is a single-column edition by Samuil Petkov of the paper linked above. The layout, navigation and links have been updated, with minor editorial changes for clarity. This edition remains under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Use the Hexagon version for the original pagination and citation.
