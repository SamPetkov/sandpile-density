/- Lean 4.35.0-rc2 port of Sandpile.ShellLocal from the Lean 4.31.0 project.
   The local imports use the Port prefix. The namespace is unchanged. -/
import PortShellExcess
import PortShellPinned
import PortShellCapacity

/-!
# Comparing the actual heights with the attachment table

The pinned script is the root odometer minus the nonroot odometer.
Conservation identifies its Laplacian with the final heights. Burning
comparison bounds their total from above. After all vertices have
toppled, the last topplings give a burn order, so uniqueness gives
the tabulated total and its exact excess over the internal edge count.
-/

namespace Sandpile.Density.Shell

open Sandpile.Duality Sandpile.Attachments
open scoped Classical

variable {d E D : ℕ} {ω : Bond d → Bool} {U Z S : Finset (Vertex d)} {r : Vertex d}
    {H F last : Vertex d → ℕ}

theorem CertifiedShape.gains (hc : CertifiedShape r S E D)
    (hrun : RunData ω U Z H F last)
    (ha : ω ∈ inducedAttachment r S) (hsub : insert r S ⊆ U) :
    (∑ x ∈ S, H x) + D ≤ (∑ x ∈ S, openCapacity ω x) ∧
    (Disjoint (insert r S) Z → (∑ x ∈ S, H x) = openEdgesOn ω S + E) := by
  obtain ⟨n, G, φ, v, hm, hv, he, hd⟩ := hc
  obtain ⟨hlap, hs, hb⟩ := hm.pinned hrun ha hsub
  have hp : Stable G (G.lap (pinned (F r) (F ∘ φ))) := by rwa [hlap]
  have hnonneg : ∀ i, 0 ≤ G.capacity i :=
    fun i => (hs i).1.trans (hs i).2
  have hcap : total G.sites G.capacity = ((∑ x ∈ S, openCapacity ω x : ℕ) : ℤ) := by
    simpa only [Nat.cast_sum] using hm.capacity ha hnonneg
  have hsum : total G.sites (G.lap (pinned (F r) (F ∘ φ))) =
      ((∑ x ∈ S, H x : ℕ) : ℤ) := by
    rw [hlap]
    simpa only [Nat.cast_sum] using hm.total H
  constructor
  · have hh := (burning_comparison G hp hv).2
    rw [hsum] at hh
    rw [hcap] at hd
    omega
  · intro hfull
    have hr : G.Recurrent (G.lap (pinned (F r) (F ∘ φ))) := by
      rw [hlap]
      exact recurrent_of_burns G hs (hb hfull)
    rw [burning_unique G hr hv] at hsum
    rw [hm.edges ha, hsum] at he
    omega

/-- All four entries of the height table, at arbitrary lattice translates. -/
theorem AttachmentIndex.gains (i : AttachmentIndex d) (t : Vertex d)
    (hrun : RunData ω U Z H F last)
    (ha : ω ∈ inducedAttachment (i.root + t) (i.nonroots.image (fun z => z+t)))
    (hsub : insert (i.root + t) (i.nonroots.image (fun z => z+t)) ⊆ U) :
    (∑ x ∈ i.nonroots.image (fun z => z+t), H x) + i.deficit ≤
      (∑ x ∈ i.nonroots.image (fun z => z+t), openCapacity ω x) ∧
    (Disjoint (insert (i.root + t) (i.nonroots.image (fun z => z+t))) Z →
      (∑ x ∈ i.nonroots.image (fun z => z+t), H x) =
        openEdgesOn ω (i.nonroots.image (fun z => z+t)) + i.excess) :=
  (i.certificate.translate t).gains hrun ha hsub

end Sandpile.Density.Shell
