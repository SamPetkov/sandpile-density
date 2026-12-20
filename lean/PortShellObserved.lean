/- Lean 4.35.0-rc2 port of Sandpile.ShellObserved from the Lean 4.31.0 project.
   The local imports use the Port prefix. The namespace is unchanged. -/
import PortShellBonds

/-!
# Measurability of induced attachments

The local bond prescription is a countable intersection of coordinate
events. The remaining condition is that the root reaches infinity while
avoiding the nonroots.
-/

open Set MeasurableSpace

namespace Sandpile.Density.Shell

/-- The attachment event is measurable for any finite set of nonroots. -/
theorem measurable_inducedAttachment {d : ℕ} (r : Vertex d) (S : Finset (Vertex d)) :
    MeasurableSet (inducedAttachment r S) := by
  classical
  have : Countable (Bond d) := by unfold Bond; infer_instance
  have hfield : bondField (opens (I := Bond d)) univ ≤
      (inferInstance : MeasurableSpace (Bond d → Bool)) := by
    apply generateFrom_le
    rintro _ ⟨e, _, rfl⟩
    exact measurable_opens e
  have hreach : MeasurableSet (infiniteReach opens (S : Set (Vertex d))ᶜ r) :=
    hfield _ (measurable_infiniteReach opens _ univ r (fun _ _ _ _ _ _ => mem_univ _))
  let test (e : Bond d) : Set (Bond d → Bool) :=
    {ω | (∃ z ∈ e.val, z ∈ S) → (ω e = true ↔ e ∈ internal r S)}
  have htest (e : Bond d) : MeasurableSet (test e) := by
    by_cases ht : ∃ z ∈ e.val, z ∈ S
    · by_cases hi : e ∈ internal r S
      · simpa only [test, ht, true_implies, hi, iff_true, opens] using measurable_opens e
      · simpa only [test, ht, true_implies, hi, iff_false, opens, compl_ofPred]
          using (measurable_opens e).compl
    · have hfull : test e = univ := by
        ext ω
        exact iff_of_true (fun h => (ht h).elim) (mem_univ _)
      rw [hfull]
      exact MeasurableSet.univ
  have heq : inducedAttachment r S =
      (⋂ e, test e) ∩ infiniteReach opens (S : Set (Vertex d))ᶜ r := by
    ext ω
    simp only [inducedAttachment, mem_ofPred_eq, mem_inter_iff, mem_iInter, test]
  rw [heq]
  exact (MeasurableSet.iInter htest).inter hreach

end Sandpile.Density.Shell
