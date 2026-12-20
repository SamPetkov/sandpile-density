import PortTip
import SandpilePercolationBall.Walk.HeatKernelBridge
import SandpilePercolationBall.Sandpile.Legal
import Mathlib.Data.Finset.Preimage

/-!
# The firing graph on the infinite cluster

Restrict the neighbour finset of the transported open graph to sites in
the infinite cluster. Every open neighbour of such a site lies in the same
cluster, so the restriction preserves the degree.
-/

namespace SandpileBall

variable {d : ℕ}

private noncomputable def tipNeighbors (ω : Config d) (x : ↥(infiniteCluster ω)) :
    Finset (↥(infiniteCluster ω)) :=
  ((LatticeProb.Percolation.openGraph (toLatticeConfig ω)).neighborFinset x.val).preimage
    Subtype.val Subtype.val_injective.injOn

private theorem tipNeighbors_mem (ω : Config d) (x y : ↥(infiniteCluster ω)) :
    y ∈ (tipNeighbors ω x).toList ↔ OpenAdj ω x.val y.val := by
  rw [Finset.mem_toList, tipNeighbors, Finset.mem_preimage, SimpleGraph.mem_neighborFinset,
    latticeOpenGraph_adj_toLatticeConfig_iff]

private theorem tipNeighbors_image (ω : Config d) (x : ↥(infiniteCluster ω)) :
    (tipNeighbors ω x).image Subtype.val =
      (LatticeProb.Percolation.openGraph (toLatticeConfig ω)).neighborFinset x.val := by
  ext y
  rw [Finset.mem_image, SimpleGraph.mem_neighborFinset, latticeOpenGraph_adj_toLatticeConfig_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (tipNeighbors_mem ω x z).mp (Finset.mem_toList.mpr hz)
  · intro h
    have hr : (openGraph ω).Reachable x.val y := SimpleGraph.Adj.reachable h
    have hy : y ∈ infiniteCluster ω := by
      change (cluster ω y).Infinite
      exact Set.Infinite.mono (fun _ hz => hr.symm.trans hz)
        (show (cluster ω x.val).Infinite from x.property)
    exact ⟨⟨y, hy⟩, Finset.mem_toList.mp ((tipNeighbors_mem ω x ⟨y, hy⟩).mpr h), rfl⟩

private theorem tipNeighbors_degree (ω : Config d) (x : ↥(infiniteCluster ω)) :
    (tipNeighbors ω x).toList.length = degree ω x.val := by
  rw [Finset.length_toList, ← Finset.card_image_of_injective _ Subtype.val_injective,
    tipNeighbors_image]
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, degree, bondIndicator] using
    sum_neighborFinset_latticeOpenGraph ω x.val (fun _ => (1 : ℕ))

private theorem count_symmetric {α : Type*} [DecidableEq α] (adj : α → List α)
    (hn : ∀ x, (adj x).Nodup) (hs : ∀ x y, y ∈ adj x → x ∈ adj y) (x y : α) :
    (adj x).count y = (adj y).count x := by
  by_cases h : y ∈ adj x
  · rw [List.count_eq_one_of_mem (hn x) h, List.count_eq_one_of_mem (hn y) (hs x y h)]
  · rw [List.count_eq_zero.mpr h, List.count_eq_zero.mpr (mt (hs y x) h)]

/-- The locally finite graph used to run a sandpile on the infinite cluster. -/
noncomputable def tipGraph (ω : Config d) : Sandpile.Tip.Graph (↥(infiniteCluster ω)) where
  adj x := (tipNeighbors ω x).toList
  positive x := by rw [tipNeighbors_degree]; exact one_le_degree x.property
  symmetric := count_symmetric (fun x => (tipNeighbors ω x).toList)
    (fun _ => Finset.nodup_toList _)
    (fun x y h => (tipNeighbors_mem ω y x).mpr ((tipNeighbors_mem ω x y).mp h).symm)

theorem tipGraph_nodup (ω : Config d) (x : ↥(infiniteCluster ω)) :
    ((tipGraph ω).adj x).Nodup :=
  Finset.nodup_toList _

theorem tipGraph_mem (ω : Config d) (x y : ↥(infiniteCluster ω)) :
    y ∈ (tipGraph ω).adj x ↔ OpenAdj ω x.val y.val :=
  tipNeighbors_mem ω x y

theorem tipGraph_degree (ω : Config d) (x : ↥(infiniteCluster ω)) :
    ((tipGraph ω).adj x).length = degree ω x.val :=
  tipNeighbors_degree ω x

/-- Forgetting the subtype in the firing list recovers all open neighbours. -/
theorem tipGraph_neighbors (ω : Config d) (x : ↥(infiniteCluster ω)) :
    ((tipGraph ω).adj x).toFinset.image Subtype.val =
      (LatticeProb.Percolation.openGraph (toLatticeConfig ω)).neighborFinset x.val := by
  change (tipNeighbors ω x).toList.toFinset.image Subtype.val = _
  rw [Finset.toList_toFinset, tipNeighbors_image]

end SandpileBall
