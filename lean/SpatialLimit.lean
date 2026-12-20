import Spatial
import RemovePole
import ProfileMass

/-! # The whole spatial toppling measure

The pole contributes no residual atom. The theorem uses the same conductivity
and bulk density for both the total number of topplings and their spatial law.
-/

open MeasureTheory Filter Topology BoundedContinuousFunction SandpileBall

namespace SandpileIntegration

theorem ae_spatial (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∃ κ : ℝ, IsHomogenizedDiffusivity d p κ ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ ω ∂(percolation d p),
        ∀ (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ),
          (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
            ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) →
          (∀ φ : Space d →ᵇ ℝ,
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
                (heights ω (o n) n (u n) x : ℝ) * φ (scaledPosition d (o n) n x))
              atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
          Tendsto (fun n : ℕ => (∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ)) /
              (n * scale d n ^ 2)) atTop
              (𝓝 (ballRadius d ρ ^ 2 / (2 * (d + 2) * κ))) ∧
          ∀ φ : Space d →ᵇ ℝ,
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
              ((u n x : ℝ) / scale d n ^ 2) * φ (scaledPosition d (o n) n x))
              atTop (𝓝 (percolationProbability d p * ∫ X, odometerProfile d
                (percolationProbability d p * κ) ρ X * φ X)) := by
  obtain ⟨κ, hκ, ρ, hρ, ha⟩ := ae_spatial_off_pole d hd p hpc hp
  let θ := percolationProbability d p
  have hθ : 0 < θ := percolationProbability_pos (by omega) (goodCubeEstimate hd hpc)
  let P := odometerProfile d (θ * κ) ρ
  refine ⟨κ, hκ, ρ, hρ, ?_⟩
  filter_upwards [ha] with ω hω
  intro C o u hu
  obtain ⟨hgrain, hmass, hspatial⟩ := hω C o u hu
  refine ⟨hgrain, hmass, ?_⟩
  let F (n : ℕ) (φ : Space d →ᵇ ℝ) :=
    (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
      ((u n x : ℝ) / scale d n ^ 2) * φ (scaledPosition d (o n) n x)
  have reduce : ∀ᶠ n in atTop, ∃ D : Finset (Site d),
      (∀ φ : Space d →ᵇ ℝ, F n φ = (n : ℝ)⁻¹ * ∑ x ∈ D,
        ((u n x : ℝ) / scale d n ^ 2) * φ (scaledPosition d (o n) n x)) ∧
      (∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ)) = ∑ x ∈ D, (u n x : ℝ) := by
    classical
    filter_upwards [hu] with n hn
    let D := hn.2.2.finite_support.toFinset.filter (· ∈ infiniteCluster ω)
    have hD : (D : Set (Site d)) ⊆ infiniteCluster ω :=
      fun x hx => (Finset.mem_filter.mp hx).2
    have mem (x : Site d) (hx : x ∈ infiniteCluster ω) (hx' : u n x ≠ 0) : x ∈ D :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hx', hx⟩
    refine ⟨D, ?_, ?_⟩
    · intro φ
      unfold F
      congr 1
      refine finsum_mem_eq_sum_of_subset _ ?_ hD
      intro x hx
      exact mem x hx.1 fun e => hx.2 (by simp [e])
    · refine finsum_mem_eq_sum_of_subset _ ?_ hD
      intro x hx
      exact mem x hx.1 fun e => hx.2 (by simp [e])
  have hg : Integrable (fun X => θ * P X) :=
    (integrable_odometerProfile hd hρ (θ * κ)).const_mul θ
  have eq (φ : Space d →ᵇ ℝ) :
      (∫ X, θ * P X * φ X) = θ * ∫ X, P X * φ X := by
    simp only [mul_assoc, integral_const_mul]
  intro φ
  rw [← eq φ]
  refine remove_pole hd F hg ?_ ?_ ?_ ?_ φ
  · filter_upwards [reduce] with n hn
    obtain ⟨D, hD, _⟩ := hn
    intro f g hfg
    rw [hD, hD]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (hfg _) (by positivity)) (by positivity)
  · filter_upwards [reduce] with n hn
    obtain ⟨D, hD, _⟩ := hn
    intro c f
    have hc (x : Space d) : (const (Space d) c) x = c := rfl
    simp only [hD, coe_add, hc, coe_one, coe_neg, Pi.add_apply, Pi.neg_apply,
      Pi.one_apply, mul_one, mul_add, mul_neg,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul]
    exact ⟨by ring, trivial⟩
  · rw [integral_const_mul, integral_odometerProfile hd hθ hκ.1 hρ]
    apply hmass.congr'
    filter_upwards [reduce] with n hn
    obtain ⟨D, hD, huD⟩ := hn
    rw [hD, huD]
    simp only [coe_one, Pi.one_apply, mul_one, ← Finset.sum_div]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro f hc hz
    rw [eq f]
    exact hspatial f hc hz

end SandpileIntegration
