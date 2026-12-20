import RectangleLimit
import RecordLaw
import JointCore
import ProfileTime

/-! # Sampling both the time and the position of a firing

The list counts a site with multiplicity. There is one probability-one event
for all admissible arrays of starting points and completed legal lists.
The test reads the position in units of the radius at the time of addition.
-/

open BoundedContinuousFunction Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

theorem ae_joint_record (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∃ κ : ℝ, IsHomogenizedDiffusivity d p κ ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ ω ∂(percolation d p),
        ∀ C : ℝ, 0 < C → ∀ (o : ℕ → Site d) (r : ℕ → ℕ → List (Site d)),
        (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n ∧
          ∀ m < n,
            let η := finalConfig ω (pointMass (o n) m) (recordThrough (r n) m) +
              pointMass (o n) 1
            IsLegalSequence ω η (r n m) ∧ IsStable ω (finalConfig ω η (r n m))) →
        (∀ φ : Space d →ᵇ ℝ,
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
              (heights ω (o n) n (firingCount (recordThrough (r n) n)) x : ℝ) * φ (scaledPosition d (o n) n x))
            atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
        Tendsto (fun n : ℕ => ((recordThrough (r n) n).length : ℝ) / (n * scale d n ^ 2))
          atTop (𝓝 (ballRadius d ρ ^ 2 / (2 * (d + 2) * κ))) ∧
        (∀ᶠ n in atTop, 0 < (recordThrough (r n) n).length) ∧
        ∀ H : ℝ × Space d →ᵇ ℝ,
          Tendsto (fun n : ℕ =>
            (∑ i ∈ Finset.range n, ((r n i).map fun x =>
              record_slice H (ballRadius d ρ) (((i : ℝ) + 1) / n)
                (scaledPosition d (o n) n x)).sum) /
              ((recordThrough (r n) n).length : ℝ)) atTop
            (𝓝 (∫ z, H (sampleTime d z, samplePoint d z) ∂sampleLaw d)) := by
  obtain ⟨κ,hκ,ρ,hρ,ha⟩ := ae_record_interval d hd p hpc hp
  have hθ : 0 < percolationProbability d p :=
    percolationProbability_pos (by omega) (goodCubeEstimate hd hpc)
  have hb : 0 < ballRadius d ρ := ballRadius_pos hρ
  have hc : 0 < ballRadius d ρ ^ 2 / (2 * (d + 2) * κ) := by
    have := hκ.1
    positivity
  refine ⟨κ,hκ,ρ,hρ,?_⟩
  filter_upwards [ha, ae_record_time_cdf d hd p hpc hp,
    ae_record_confinement d hd p hpc hp] with ω hw hcdfs hconf
  intro C hC o r hr
  obtain ⟨hg,hm,hpos,ht⟩ := hw C hC o r hr
  obtain ⟨K,hK,hh⟩ := hconf C hC o r hr
  refine ⟨hg,hm,hpos, joint_record_of_intervals hd hb o r hh (hcdfs C hC o r hr).2 ?_⟩
  intro s t hs hst ht1 φ
  have H := (ht s t hs hst ht1 φ).2
  dsimp only at H
  rw [profile_time_product hd hθ hκ.1 hρ hs hst ht1 φ, mul_div_cancel_left₀ _ hc.ne'] at H
  exact H

end SandpileIntegration
