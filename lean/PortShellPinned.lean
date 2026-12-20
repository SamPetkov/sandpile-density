/- Lean 4.35.0-rc2 port of Sandpile.ShellPinned from the Lean 4.31.0 project.
   The local imports use the Port prefix. The namespace is unchanged. -/
import PortShellMatrix

/-!
# Pinned potentials and last topplings on an attachment

At a nonroot, the height is the sum of incoming toppling counts minus
the number sent to the neighbours. Subtracting the local count from
the root count gives the potential for the reduced Laplacian. If every
vertex of the attachment toppled, the order of the last topplings is
also a burning order.
-/

namespace Sandpile.Density.Shell

open Sandpile.Duality
open scoped Classical

variable {d n : ℕ} {G : Network (Fin n)} {r : Vertex d}
  {S : Finset (Vertex d)} {φ : Fin n → Vertex d} {ω : Bond d → Bool}
  {U Z : Finset (Vertex d)} {H F last : Vertex d → ℕ}

private theorem balance_differences (hr : RunData ω U Z H F last)
    {x : Vertex d} (hx : x ∈ U) (hneigh : ∀ y, bondAdj ω x y → y ∈ U) :
    (∑ y ∈ U.filter (bondAdj ω x), ((F y : ℤ) - F x)) = (H x : ℤ) := by
  have hb := hr.balance x hx hneigh
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm,
    ← Nat.cast_sum, ← hb]
  simp [openDegreeOn]

private theorem paid_internal (hr : RunData ω U Z H F last)
    (hS : S ⊆ U \ Z) {x : Vertex d} (hx : x ∈ S) :
    (∑ y ∈ S.filter (bondAdj ω x), if last x ≤ last y then 1 else 0 : ℤ) ≤ H x := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  apply Int.ofNat_le.mpr
  refine le_trans (Finset.card_le_card ?_) (hr.paid x (hS hx))
  intro y hy
  obtain ⟨hy', hle⟩ := Finset.mem_filter.mp hy
  obtain ⟨hyS, hxy⟩ := Finset.mem_filter.mp hy'
  have hlt : last x < last y := by
    refine lt_of_le_of_ne hle fun heq => ?_
    have hsame : x = y := hr.ordered (hS hx) (hS hyS) heq
    subst y
    obtain ⟨i, hi, _⟩ := bondAdj_neighbor hxy
    simp at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hS hyS, hlt⟩, hxy⟩

/-- The pinned script gives the observed stable height on the nonroots.
When the whole attachment toppled, this height passes the burning test. -/
theorem ShapeMap.pinned (hm : ShapeMap G r S φ) (hr : RunData ω U Z H F last)
    (ha : ω ∈ inducedAttachment r S) (hsub : insert r S ⊆ U) :
    (G.lap (Sandpile.Attachments.pinned (F r) (F ∘ φ)) = fun i => (H (φ i) : ℤ)) ∧
      Sandpile.Attachments.Stable G (fun i => (H (φ i) : ℤ)) ∧
      (Disjoint (insert r S) Z →
        Sandpile.Attachments.Burns G (fun i => (H (φ i) : ℤ)) (last ∘ φ)) := by
  have hmem (i : Fin n) : φ i ∈ U :=
    hsub (Finset.mem_insert_of_mem (hm.mem i))
  refine ⟨?_, ?_, ?_⟩
  · funext i
    rw [Sandpile.Attachments.lap_pinned]
    exact (hm.fullRow ha hsub i (fun y => (F y : ℤ) - F (φ i))).trans
      (balance_differences hr (hmem i) (hm.neighbors ha hsub i))
  · intro i
    refine ⟨Int.natCast_nonneg _, ?_⟩
    change (H (φ i) : ℤ) ≤ G.capacity i
    rw [Network.capacity, hm.degree ha hsub i]
    have hs := hr.stable (φ i) (hmem i) (hm.neighbors ha hsub i)
    omega
  · intro hdis i
    have hactive : S ⊆ U \ Z := by
      intro y hy
      have hmemb : y ∈ insert r S := Finset.mem_insert_of_mem hy
      exact Finset.mem_sdiff.mpr ⟨hsub hmemb, Finset.disjoint_left.mp hdis hmemb⟩
    have hrow := hm.internalRow ha i (fun y => if last (φ i) ≤ last y then 1 else 0)
    simp only [mul_ite, mul_one, mul_zero] at hrow
    simp only [Network.inside, Function.comp_apply, decide_eq_true_eq]
    rw [hrow]
    exact paid_internal hr hactive (hm.mem i)

end Sandpile.Density.Shell
