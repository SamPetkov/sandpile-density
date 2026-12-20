import SampleRecord

/-!
# Position at the time of an addition

An entry of the record indexed by `i` belongs to addition `i+1`. Its spatial
coordinate in units of the radius at that addition is independent of the
terminal length of the record.
-/

open SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

/-- At time fraction `(i+1)/n`, the terminal scale cancels from the test. -/
theorem record_slice_position {d n : ℕ} (H : ℝ × Space d →ᵇ ℝ) (b : ℝ)
    (o : Site d) (hn : 0 < n) (i : ℕ) (x : Site d) :
    record_slice H b (((i : ℝ) + 1) / n) (scaledPosition d o n x) =
      H (((i : ℝ) + 1) / n, (b * scale d (i + 1))⁻¹ • (toEuclidean x - toEuclidean o)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [record_slice_apply, scaledPosition, smul_smul, scale, scale, Nat.cast_add, Nat.cast_one,
    Real.div_rpow (by positivity) hn'.le, ← mul_inv, mul_assoc,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hn' _).ne']

/-- The change of scale preserves every occurrence in the list, including
repeated firings of the same site. The empty record gives two empty sums. -/
theorem record_slice_position_sum {d : ℕ} (H : ℝ × Space d →ᵇ ℝ) (b : ℝ)
    (o : Site d) (r : ℕ → List (Site d)) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((r i).map fun x =>
      record_slice H b (((i : ℝ) + 1) / n) (scaledPosition d o n x)).sum) =
    ∑ i ∈ Finset.range n, ((r i).map fun x =>
      H (((i : ℝ) + 1) / n, (b * scale d (i + 1))⁻¹ • (toEuclidean x - toEuclidean o))).sum := by
  refine Finset.sum_congr rfl fun i hi => ?_
  have hn : 0 < n := (Nat.zero_le i).trans_lt (Finset.mem_range.mp hi)
  simp_rw [record_slice_position H b o hn i]

end SandpileIntegration
