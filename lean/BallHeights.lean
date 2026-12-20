import SandpilePercolationBall.Walk.HeatKernelBridge
import SandpilePercolationBall.Sandpile.LeastAction

/-!
# The amount sent to an open neighbour

The upstream dynamics use a signed Laplacian. In the comparison with the
list-based model we need the exact change at a neighbour, including its
multiplicity. Each open bond contributes exactly one.
-/

namespace SandpileBall

variable {d : ℕ} {ω : Config d} {x y : Site d}

theorem fire_apply_openAdj (η : Site d → ℤ) (h : OpenAdj ω y x) :
    fire ω x η y = η y + 1 := by
  let G := LatticeProb.Percolation.openGraph (toLatticeConfig ω)
  have hm : x ∈ G.neighborFinset y := by
    rw [SimpleGraph.mem_neighborFinset]
    exact (latticeOpenGraph_adj_toLatticeConfig_iff _ _ _).mpr h
  have he : laplacian ω (fun z => if z = x then (1 : ℤ) else 0) y =
      ∑ z ∈ G.neighborFinset y, (0 - if z = x then (1 : ℤ) else 0) := by
    unfold G
    rw [sum_neighborFinset_latticeOpenGraph, laplacian]
    simp only [ite_eq_right h.ne]
  rw [fire, Pi.sub_apply, he, Finset.sum_eq_single x]
  · simp
  · intro z _ hne
    simp [hne]
  · exact fun hn => False.elim (hn hm)

end SandpileBall
