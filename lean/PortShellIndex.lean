/- Lean 4.35.0-rc2 port of Sandpile.ShellIndex from the Lean 4.31.0 project.
   The local imports use the Port prefix. The namespace is unchanged. -/
import PortShellSeparate

/-!
# Canonical orientations and roots for the attachment count

Squares use increasing pairs of axes. For a ladder the first axis is
the long one. The local coordinates begin at one, and an arbitrary
translation of these coordinates determines the position of the shape.
-/

namespace Sandpile.Density.Shell

/-- All rooted attachment types before translation. Only the square with
an extra leaf needs a label for its exterior bond. -/
inductive AttachmentIndex (d : ℕ) where
  | bare (a b : Fin d) (hab : a < b) (r : Vertex d) (hr : r ∈ sq a b)
  | leaf (a b : Fin d) (hab : a < b) (r : Vertex d) (hr : r ∈ sq a b) (j : Fin (2*d-2))
  | ladder (a b : Fin d) (hab : a ≠ b) (r : Vertex d) (hr : r ∈ lad a b)

namespace AttachmentIndex

variable {d : ℕ}

/-- The local coordinates of the root. -/
def root : AttachmentIndex d → Vertex d
  | .bare _ _ _ r _ => r
  | .leaf _ _ _ r _ _ => r
  | .ladder _ _ _ r _ => r

/-- The square or ladder before adding a leaf. -/
def core : AttachmentIndex d → Finset (Vertex d)
  | .bare a b _ _ _ => sq a b
  | .leaf a b _ _ _ _ => sq a b
  | .ladder a b _ _ _ => lad a b

/-- The sites where the height contributes to the attachment gain. -/
noncomputable def nonroots : AttachmentIndex d → Finset (Vertex d)
  | .bare a b _ r _ => (sq a b).erase r
  | .leaf a b _ r _ j => (insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r
  | .ladder a b _ r _ => (lad a b).erase r

/-- The excess over the internal edge count after every site has toppled. -/
def excess : AttachmentIndex d → ℕ
  | .bare .. => 0
  | .leaf .. => 1
  | .ladder a _ _ r _ => if r a = 1 ∨ r a = 4 then 2 else 1

/-- The minimum amount of unused stable capacity. -/
def deficit : AttachmentIndex d → ℕ
  | .bare .. => 1
  | .leaf .. => 0
  | .ladder a _ _ r _ => if r a = 1 ∨ r a = 4 then 1 else 2

theorem packing (i : AttachmentIndex d) : PackingShape i.root i.core i.nonroots := by
  cases i with
  | bare a b h r hr => exact packingShape_sq h.ne hr
  | leaf a b h r hr j => exact packingShape_ext h.ne j hr
  | ladder a b h r hr => exact packingShape_lad h hr

end AttachmentIndex

end Sandpile.Density.Shell
