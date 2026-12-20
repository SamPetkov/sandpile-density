import InnerBox

/-!
# An interior window away from the source

With upper endpoint R/(4d) in every coordinate, the sum of the
coordinates is at most R/4. The positive lower endpoint excludes zero.
-/

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

/-- A nondegenerate axis box strictly inside the half-radius ball. -/
theorem exists_grain_box {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ (0 : Space d) ∉ axisBox a b ∧
      axisBox a b ⊆ Metric.ball (0 : Space d) (R / 2) := by
  have hd₀ : 0 < d := by omega
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd₀
  let t := R / 4 / (d : ℝ)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨fun _ => t / 2, fun _ => t, fun _ => half_lt_self ht, ?_, ?_⟩
  · intro h
    exact (half_pos ht).not_ge (h ⟨0, hd₀⟩).1
  intro x hx
  have hcoord (i : Fin d) : |x i| ≤ t := by
    rw [abs_of_nonneg ((half_pos ht).le.trans (hx i).1)]
    exact (hx i).2
  rw [Metric.mem_ball, dist_zero_right]
  calc
    ‖x‖ ≤ ∑ i, |x i| := by
      rw [EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_⟩
      simp only [Real.norm_eq_abs]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => abs_nonneg _
    _ ≤ ∑ _i : Fin d, t := Finset.sum_le_sum fun i _ => hcoord i
    _ = R / 4 := by simp [t, mul_div_cancel₀ _ hd'.ne']
    _ < R / 2 := by linarith

end SandpileIntegration
