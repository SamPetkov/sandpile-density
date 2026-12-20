/- Lean 4.35.0-rc2 port of Sandpile.ShellCorrection from the Lean 4.31.0 project.
   The local imports use the Port prefix. The namespace is unchanged. -/
import PortShellLoss
import PortShellPartial
import PortShellDisjoint

/-!
# Recovering the lower bound on a partially toppled box

A lower bound on the toppled sites counts only attachments entirely among
them. The sites which did not topple retain the grains crossing into their
region. Its internal bonds and all omitted attachment gains fit together
in the allowance of `d` grains per untoppled site.
-/

namespace Sandpile.Density.Shell

open Finset
open scoped Classical

variable {d : ℕ} {ω : Bond d → Bool} {U Z : Finset (Vertex d)} {H : Vertex d → ℕ}
    {ι : Type*} {I : Finset ι} {root : ι → Vertex d}
    {sites core : ι → Finset (Vertex d)} {loss : ι → ℕ}

/-- Extension from the toppled part to a finite observation set. All
quantities are natural numbers, so the correction is on the mass side. -/
theorem attachment_lower_of_toppled (hd : 2 ≤ d) (hz : Z ⊆ U)
    (ha : ∀ i ∈ I, ω ∈ inducedAttachment (root i) (sites i))
    (hshape : ∀ i ∈ I, lossShape (root i) (sites i) (loss i))
    (hroot : ∀ i ∈ I, root i ∈ Z → sites i ⊆ Z)
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (sites i) (sites j))
    (hkeep : ∀ x ∈ Z, openDegreeOn ω (U \ Z) x ≤ H x)
    (hbase : openEdgesOn ω (U \ Z) +
        (∑ i ∈ I, if Disjoint (insert (root i) (sites i)) Z then loss i else 0)
          ≤ ∑ x ∈ U \ Z, H x) :
    openEdgesOn ω U + (∑ i ∈ I, loss i) ≤ (∑ x ∈ U, H x) + d * Z.card := by
  have hbudget := attachment_loss_budget hd ha hshape hroot hdisj
  have hcross := Finset.sum_le_sum hkeep
  have hmass : (∑ x ∈ U \ Z, H x) + (∑ x ∈ Z, H x) = ∑ x ∈ U, H x :=
    Finset.sum_sdiff hz
  have hloss : (∑ i ∈ I, if Disjoint (insert (root i) (sites i)) Z then loss i else 0) +
      (∑ i ∈ I, if Disjoint (insert (root i) (sites i)) Z then 0 else loss i) =
      ∑ i ∈ I, loss i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [openEdgesOn_partition ω hz]
  omega

/-- For a legal run the path from the source determines which attachments
are wholly untoppled. The balance equation supplies the crossing grains.
The remaining input is the lower bound on the toppled part alone. -/
theorem run_attachment_correction {V : Type*} [DecidableEq V]
    {G : Sandpile.Tip.Graph V} {o : V} {n t : ℕ} {h f : V → ℕ}
    (loc : V → Vertex d) (hd : 2 ≤ d)
    (hr : Sandpile.Tip.Run G (fun x => if x = o then n else 0) h f t)
    (hgraph : ∀ x y, y ∈ G.adj x ↔ bondAdj ω (loc x) (loc y))
    (hU : ∀ z ∈ U, ∃ x, loc x = z ∧ H z = h x)
    (ho : loc o ∉ U)
    (hz : ∀ z, z ∈ Z ↔ z ∈ U ∧ ∀ x, loc x = z → f x = 0)
    (ha : ∀ i ∈ I, ω ∈ inducedAttachment (root i) (sites i))
    (hsub : ∀ i ∈ I, insert (root i) (sites i) ⊆ U)
    (hshape : ∀ i ∈ I, lossShape (root i) (sites i) (loss i))
    (hpack : ∀ i ∈ I, PackingShape (root i) (core i) (sites i))
    (hdistinct : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → (root i, sites i) ≠ (root j, sites j))
    (hbase : openEdgesOn ω (U \ Z) +
        (∑ i ∈ I, if Disjoint (insert (root i) (sites i)) Z then loss i else 0)
          ≤ ∑ x ∈ U \ Z, H x) :
    openEdgesOn ω U + (∑ i ∈ I, loss i) ≤ (∑ x ∈ U, H x) + d * Z.card := by
  have hzU : Z ⊆ U := fun z hZ => ((hz z).mp hZ).1
  refine attachment_lower_of_toppled hd hzU ha hshape ?_ ?_ ?_ hbase
  · intro i hi
    exact run_untoppled_root loc hr (fun x y => (hgraph x y).mp) ho hz (ha i hi)
      ((Finset.subset_insert _ _).trans (hsub i hi))
  · intro i hi j hj hij
    exact ((hpack i hi).disjoint (hpack j hj) (ha i hi) (ha j hj)
      (hdistinct i hi j hj hij)).1
  · intro z hzZ
    obtain ⟨x, rfl, hH⟩ := hU z (hzU hzZ)
    rw [hH]
    exact run_untoppled_retained loc hr (fun x y => (hgraph x y).mpr) hz x hzZ

end Sandpile.Density.Shell
