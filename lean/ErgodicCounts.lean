import BoxErgodic
import SandpilePercolationBall.Shape.Representation

/-!
# Empirical counts at sandpile scale

At scale n^(1/d), the observation window has volume n times its reference
volume. Dividing by this volume gives the mean per lattice site, including
the zero entries of observables supported on the infinite cluster.
-/

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

variable {d : ℕ}

private theorem normalize_window (hd : d ≠ 0) (n : ℕ) {v ε : ℝ} (hv : 0 < v)
    {w a : ℝ} (h : |scale d n ^ (-(d : ℝ)) * w - a * v| ≤ ε * v) :
    |w / (n * v) - a| ≤ ε := by
  rw [Real.rpow_neg (scale_nonneg d n), scale_rpow hd, inv_mul_eq_div] at h
  have e : w / (n * v) - a = (w / n - a * v) / v := by
    rw [sub_div, mul_div_cancel_right₀ _ hv.ne', div_div]
  rw [e, abs_div, abs_of_pos hv, div_le_iff₀ hv]
  exact h

/-- Bounded nonnegative observables, including degree multiplied by
cluster membership, averaged over any compact continuity window. -/
theorem ae_scaled_window_observable (hd : d ≠ 0) (p : unitInterval) {F : Config d → ℝ}
    (hF : Measurable F) {M : ℝ} (h₀ : ∀ ω, 0 ≤ F ω) (hM : ∀ ω, F ω ≤ M) :
    ∀ᵐ ω ∂percolation d p, ∀ J : Set (Space d), IsCompact J → volume (frontier J) = 0 →
      0 < volume.real J → ∀ C : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ∀ o : Site d, ‖toEuclidean o‖ ≤ C * scale d n →
          |(∑ᶠ x, F (shiftConfig x ω) *
              J.indicator (fun _ => (1 : ℝ)) (scaledPosition d o n x)) /
            (n * volume.real J) - (∫ η, F η ∂percolation d p)| ≤ ε := by
  filter_upwards [ae_window_observable p hF h₀ hM] with ω hw
  intro J hJ hb hv C ε hε
  filter_upwards [(tendsto_scale_atTop hd).eventually
    (hw J hJ hb C _ (mul_pos hε hv))] with n hn o ho
  exact normalize_window hd n hv (hn (toEuclidean o) ho)

/-- Normalized frequency of a translated event, uniformly over sources. -/
theorem ae_scaled_event_count (hd : d ≠ 0) (p : unitInterval)
    {A : Set (Config d)} (hA : MeasurableSet A) :
    ∀ᵐ ω ∂percolation d p, ∀ J : Set (Space d), IsCompact J → volume (frontier J) = 0 →
      0 < volume.real J → ∀ C : ℝ, ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
        ∀ o : Site d, ‖toEuclidean o‖ ≤ C * scale d n →
          |({x : Site d | shiftConfig x ω ∈ A ∧ scaledPosition d o n x ∈ J}.ncard : ℝ) /
            (n * volume.real J) - (percolation d p).real A| ≤ ε := by
  filter_upwards [ae_window_count p hA] with ω hw
  intro J hJ hb hv C ε hε
  filter_upwards [(tendsto_scale_atTop hd).eventually
    (hw J hJ hb C _ (mul_pos hε hv))] with n hn o ho
  exact normalize_window hd n hv (hn (toEuclidean o) ho)

end SandpileIntegration
