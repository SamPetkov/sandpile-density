import Rectangles
import ProfilePairing

/-! # The time density against spatial tests

All locations are in final units n^(1/d). Count an occurrence once for each
time it appears in the legal list, even if the same site fired earlier.
-/

open BoundedContinuousFunction Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

theorem ae_record_interval (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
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
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ φ : Space d →ᵇ ℝ,
          let θ := percolationProbability d p
          let c := ballRadius d ρ ^ 2 / (2 * (d + 2) * κ)
          let density := fun v : ℝ => θ * ∫ X : Space d,
            (if ‖X‖ < ballRadius d ρ * v ^ (1 / (d : ℝ)) then
              fundamentalSolution d (θ * κ) ‖X‖ -
              fundamentalSolution d (θ * κ) (ballRadius d ρ * v ^ (1 / (d : ℝ))) else 0) * φ X
          IntervalIntegrable density volume s t ∧
          Tendsto (fun n : ℕ =>
            (∑ i ∈ Finset.range n,
              if ((i : ℝ) + 1) / n ∈ Set.Ioc s t then
                ((r n i).map fun x => φ (scaledPosition d (o n) n x)).sum
              else 0) / ((recordThrough (r n) n).length : ℝ))
            atTop (𝓝 ((∫ v in s..t, density v) / c)) := by
  obtain ⟨κ, hκ, ρ, hρ, ha⟩ := ae_record_rectangles d hd p hpc hp
  have hθ : 0 < percolationProbability d p :=
    percolationProbability_pos (by omega) (goodCubeEstimate hd hpc)
  refine ⟨κ, hκ, ρ, hρ, ?_⟩
  filter_upwards [ha] with ω hω
  intro C hC o r hr
  obtain ⟨hg, hm, hp0, ht⟩ := hω C hC o r hr
  refine ⟨hg, hm, hp0, ?_⟩
  intro s t hs hst ht1 φ θ c density
  have hi : IntervalIntegrable density volume 0 s :=
    integrable_profile_pairing hd hθ hκ.1 hρ hs φ
  have hj : IntervalIntegrable density volume 0 t :=
    integrable_profile_pairing hd hθ hκ.1 hρ (hs.trans hst) φ
  have hij := hi.symm.trans hj
  refine ⟨hij, ?_⟩
  have hh := ht s t hs hst ht1 φ
  dsimp only at hh
  rw [profile_pairing hd hθ hκ.1 hρ (hs.trans hst) φ, profile_pairing hd hθ hκ.1 hρ hs φ] at hh
  have add := intervalIntegral.integral_add_adjacent_intervals hi hij
  rw [show (∫ v in s..t, density v) =
    (∫ v in (0 : ℝ)..t, density v) - ∫ v in (0 : ℝ)..s, density v from by linarith]
  exact hh

end SandpileIntegration
