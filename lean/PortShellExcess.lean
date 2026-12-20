/- Lean 4.35.0-rc2 port of Sandpile.ShellExcess from the Lean 4.31.0 project.
   The local imports use the Port prefix. Updated deprecated conditional rewrites. -/
import PortShellShape
import PortShellIndex
import PortShellBudget

/-!
# The local height table for translated attachments

Each of the four rows consists of a labelled reduced network and a recurrent
Laplacian. The excess and the deficit are two integer differences of totals
on this same network. Translation preserves the labelling.
-/

namespace Sandpile.Density.Shell

open Sandpile.Duality Sandpile.Attachments
open scoped Classical

variable {d : ℕ} {r : Vertex d} {S : Finset (Vertex d)}

private theorem neighbor_shift (x y t : Vertex d) :
    neighbor (x+t) (y+t) ↔ neighbor x y := by
  simp only [neighbor, Pi.add_apply, add_sub_add_right_eq_sub, add_left_inj]

theorem ShapeMap.translate {n : ℕ} {G : Network (Fin n)} {φ : Fin n → Vertex d}
    (hm : ShapeMap G r S φ) (t : Vertex d) :
    ShapeMap G (r+t) (S.image (fun z => z+t)) (fun i => φ i + t) where
  root_out := by simpa using hm.root_out
  inj := fun _ _ he => hm.inj (add_right_cancel he)
  image := by rw [← hm.image, Finset.image_image]; rfl
  bonds i j := by rw [hm.bonds, neighbor_shift]
  exits i := by rw [hm.exits, neighbor_shift]

/-- A recurrent Laplacian with its edge excess and capacity deficit. -/
def CertifiedShape (r : Vertex d) (S : Finset (Vertex d)) (E D : ℕ) : Prop :=
  ∃ (n : ℕ) (G : Network (Fin n)) (φ : Fin n → Vertex d) (v : Fin n → ℤ),
    ShapeMap G r S φ ∧ G.Recurrent (G.lap v) ∧
    total G.sites (G.lap v) - internalEdges G = (E : ℤ) ∧
    total G.sites G.capacity - total G.sites (G.lap v) = (D : ℤ)

theorem CertifiedShape.translate {E D : ℕ} (h : CertifiedShape r S E D) (t : Vertex d) :
    CertifiedShape (r+t) (S.image (fun z => z+t)) E D := by
  obtain ⟨n, G, φ, v, hm, hv⟩ := h
  exact ⟨n, G, _, v, hm.translate t, hv⟩

theorem AttachmentIndex.certificate (i : AttachmentIndex d) :
    CertifiedShape i.root i.nonroots i.excess i.deficit := by
  cases i with
  | bare a b h r hr =>
    obtain ⟨φ, hm⟩ := sq_map h.ne hr
    refine ⟨3, square, φ, _, hm, square_certificate.2, ?_⟩
    rw [square_certificate.1]
    simp only [AttachmentIndex.excess, AttachmentIndex.deficit]
    decide
  | leaf a b h r hr j =>
    obtain ⟨φ, hm⟩ := leaf_map h.ne j hr
    refine ⟨4, leafSquare, φ, _, hm, leaf_square_certificate.2, ?_⟩
    rw [leaf_square_certificate.1]
    simp only [AttachmentIndex.excess, AttachmentIndex.deficit]
    decide
  | ladder a b h r hr =>
    obtain ⟨φ, hm⟩ := lad_map h hr
    simp only [AttachmentIndex.excess, AttachmentIndex.deficit,
      AttachmentIndex.root, AttachmentIndex.nonroots]
    by_cases hc : r a = 1 ∨ r a = 4
    · rw [ite_eq_left hc] at hm
      rw [ite_eq_left hc, ite_eq_left hc]
      refine ⟨7, corner, φ, _, hm, corner_certificate.2, ?_⟩
      rw [corner_certificate.1]
      decide
    · rw [ite_eq_right hc] at hm
      rw [ite_eq_right hc, ite_eq_right hc]
      refine ⟨7, Sandpile.Attachments.interior, φ, _, hm, interior_certificate.2, ?_⟩
      rw [interior_certificate.1]
      decide

theorem AttachmentIndex.loss (i : AttachmentIndex d) :
    lossShape i.root i.nonroots i.excess := by
  cases i with
  | bare a b h r hr => exact sq_lossShape h.ne hr
  | leaf a b h r hr j => exact ext_lossShape h.ne j hr
  | ladder a b h r hr =>
    apply lad_lossShape h hr
    change (if r a = 1 ∨ r a = 4 then 2 else 1) ≤ 2
    split <;> decide

end Sandpile.Density.Shell
