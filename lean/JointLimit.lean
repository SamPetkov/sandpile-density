import JointLaw
import UniformTest
import Instantaneous

/-! # The joint limit in the units of the growing pile

For each test and tolerance the threshold is independent of the starting
point and of the choice of legal stabilizations. The position in the i-th
list is divided by the radius for i + 1 grains, even in a record of n grains.
-/

open Filter Topology MeasureTheory SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

theorem ae_uniform_joint_limit (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∃ κ : ℝ, IsHomogenizedDiffusivity d p κ ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ ω ∂(percolation d p),
        (∀ C : ℝ, 0 < C → ∀ (o : ℕ → Site d) (r : ℕ → ℕ → List (Site d)),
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
          atTop (𝓝 (ballRadius d ρ ^ 2 / (2 * (d + 2) * κ)))) ∧
        ∀ C : ℝ, 0 < C → ∀ H : ℝ × Space d →ᵇ ℝ, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n : ℕ in atTop, ∀ o ∈ infiniteCluster ω, ‖toEuclidean o‖ ≤ C * scale d n →
          ∀ r : ℕ → List (Site d),
            (∀ m < n,
              let η := finalConfig ω (pointMass o m) (recordThrough r m) + pointMass o 1
              IsLegalSequence ω η (r m) ∧ IsStable ω (finalConfig ω η (r m))) →
            0 < (recordThrough r n).length ∧
            |(∑ i ∈ Finset.range n, ((r i).map fun x =>
                H (((i : ℝ) + 1) / n, (ballRadius d ρ * scale d (i + 1))⁻¹ •
                  (toEuclidean x - toEuclidean o))).sum) /
              ((recordThrough r n).length : ℝ) -
              (∫ z, H (sampleTime d z, samplePoint d z) ∂sampleLaw d)| < ε := by
  obtain ⟨κ,hκ,ρ,hρ,ha⟩ := ae_joint_record d hd p hpc hp
  refine ⟨κ,hκ,ρ,hρ,?_⟩
  filter_upwards [ha] with ω hw
  refine ⟨fun C hC o r hr => ⟨(hw C hC o r hr).1, (hw C hC o r hr).2.1⟩, ?_⟩
  intro C hC H ε hε
  have ht := uniform_joint_test_of_sequences hd (ω := ω) (ballRadius_pos (d := d) hρ)
    (fun C' hC' o r hr => (hw C' hC' o r hr).2.2.2) C hC H ε hε
  filter_upwards [ht] with n hn
  intro o ho hb r hr
  have hh := hn o ho hb r hr
  rw [record_slice_position_sum] at hh
  exact hh

end SandpileIntegration
