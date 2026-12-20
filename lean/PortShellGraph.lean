/- Lean 4.35.0-rc2 port of Sandpile.ShellGraph from the Lean 4.31.0 project.
   The local imports use the Port prefix. The namespace is unchanged. -/
import PortShellLoss
import PortExtremalGraph
import PortAttachments

/-!
# Local data for the height inequalities

The order of the last topplings determines which endpoint pays for each
edge. A site with all its neighbours inside the observed region also has
an exact balance equation there. The labels of a rooted shape connect the
lattice description with its reduced graph Laplacian.
-/

namespace Sandpile.Density.Shell

open scoped Classical
open Sandpile.Duality

variable {d : ℕ}

/-- The consequences of a stable single-source run on a region away from
the source. Here `Z` is the subset that did not topple. -/
structure RunData (ω : Bond d → Bool) (U Z : Finset (Vertex d))
    (H F last : Vertex d → ℕ) : Prop where
  active : ∀ x ∈ U, x ∉ Z ↔ 0 < F x
  ordered : Set.InjOn last (↑(U \ Z) : Set (Vertex d))
  paid : ∀ x ∈ U \ Z, openDegreeOn ω ((U \ Z).filter (fun y => last x < last y)) x ≤ H x
  stable : ∀ x ∈ U, (∀ y, bondAdj ω x y → y ∈ U) → H x < openDegreeOn ω U x
  balance : ∀ x ∈ U, (∀ y, bondAdj ω x y → y ∈ U) →
    H x + F x * openDegreeOn ω U x = ∑ y ∈ U.filter (bondAdj ω x), F y

/-- A labelling of the nonroots that identifies all internal edges and
the bonds to the root. -/
structure ShapeMap {n : ℕ} (G : Network (Fin n)) (r : Vertex d)
    (S : Finset (Vertex d)) (φ : Fin n → Vertex d) : Prop where
  root_out : r ∉ S
  inj : Function.Injective φ
  image : Finset.univ.image φ = S
  bonds : ∀ i j, G.bonds i j = if neighbor (φ i) (φ j) then 1 else 0
  exits : ∀ i, G.exits i = if neighbor (φ i) r then 1 else 0

end Sandpile.Density.Shell
