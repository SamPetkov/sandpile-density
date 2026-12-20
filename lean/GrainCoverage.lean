import UniqueConstants
import SandpilePercolationBall.Main.Theorem

/-!
# Grain limits and interior toppling with the record density

At a fixed source, take one legal sequence of additions. Its completed
prefixes are odometers, so both versions of the grain limit apply to
the same empirical measures. This identifies the radius in the interior
toppling conclusion for every other sequence of odometers.
-/

open Filter Topology MeasureTheory SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

/-- At every fixed source the grain measures have density ρ in the limiting
ball, and every cluster vertex strictly inside a fixed smaller ball topples
for all sufficiently large piles. -/
theorem RecordConstants.grain_coverage {d : ℕ} (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) {κ ρ : ℝ}
    (h : RecordConstants d p κ ρ) :
    ∀ᵐ ω ∂(percolation d p), ∀ o ∈ infiniteCluster ω, ∀ u : ℕ → Site d → ℕ,
      (∀ᶠ n in atTop, IsOdometer ω o n (u n)) →
      (∀ φ : Space d →ᵇ ℝ,
        Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
            (heights ω o n (u n) x : ℝ) * φ (scaledPosition d o n x))
          atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
      (∀ ε : ℝ, 0 < ε → ε < ballRadius d ρ → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
        ‖scaledPosition d o n x‖ < ballRadius d ρ - ε → 0 < u n x) := by
  obtain ⟨_, _, _, σ, hσ, hball⟩ := sandpile_limit_ball d hd p hpc hp
  filter_upwards [h.2.2, hball] with ω hw hb
  intro o ho u hu
  have hscale : ∀ᶠ n in atTop, ‖toEuclidean o‖ ≤ 1 * scale d n := by
    simpa only [one_mul] using
      (tendsto_scale_atTop (d := d) (by omega)).eventually_ge_atTop ‖toEuclidean o‖
  obtain ⟨r, hr⟩ := exists_addition_record ω o
  have hrecord := hb 1 (fun _ => o) (fun n => firingCount (recordThrough r n)) (by
    filter_upwards [hscale] with n hn
    exact ⟨ho, hn, (record_stabilization (n := n) (ω := ω) (o := o) (r := r)
      (fun m _ => hr m)).1⟩)
  have he : σ = ρ := density_eq_of_ball_tests (d := d) (ballRadius_pos hσ)
    (ballRadius_pos h.2.1) (fun φ => tendsto_nhds_unique (hrecord.1 φ) ((hw o ho r hr).1 φ))
  have hlim := hb 1 (fun _ => o) u (by
    filter_upwards [hscale, hu] with n hn hnu
    exact ⟨ho, hn, hnu⟩)
  rw [he] at hlim
  exact ⟨hlim.1, hlim.2.2.2.1⟩

end SandpileIntegration
