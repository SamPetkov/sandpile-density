import MovingLimit
import SandpilePercolationBall.Percolation.Density
import SandpilePercolationBall.Continuum.ProfileLemmas

open MeasureTheory Filter Topology BoundedContinuousFunction SandpileBall

namespace SandpileIntegration

/-!
Test the odometer against continuous functions supported away from the pole.
The test function is kept in the estimates so that the density theorem also
controls the total error over the contributing vertices.
-/

theorem ae_spatial_off_pole (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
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
          ∀ φ : Space d →ᵇ ℝ, HasCompactSupport (⇑φ) → (0 : Space d) ∉ tsupport (⇑φ) →
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
              ((u n x : ℝ) / scale d n ^ 2) * φ (scaledPosition d (o n) n x))
              atTop (𝓝 (percolationProbability d p * ∫ X, odometerProfile d
                (percolationProbability d p * κ) ρ X * φ X)) := by
  obtain ⟨κ, hκ⟩ := exists_isHomogenizedDiffusivity hd hpc hp
  have good := goodCubeEstimate hd hpc
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) good
  obtain ⟨lam, hlam, hloc⟩ := local_density d hd p hpc hp κ hκ
  let ρ := percolationProbability d p * lam
  have hρ : 0 < ρ := mul_pos hθ hlam
  refine ⟨κ, hκ, ρ, hρ, ?_⟩
  filter_upwards [ae_isGoodEnvironment hd good (densityTail_of_goodCube hd good)
    (greenFunctionEstimate hd hpc hp hκ) hloc,
    ae_tendsto_sum_infiniteCluster (densityTail_of_goodCube hd good)] with ω hω hvol
  intro C o u hu
  refine ⟨(shape_of_isGoodEnvironment hd hκ.1 hlam hθ rfl hω C o u hu).1, ?_⟩
  constructor
  · rw [← integral_topplings_ball hd hκ.1 hρ]
    exact tendsto_total_topplings hd hκ.1 hlam hθ rfl hω C o u hu
  intro φ hc hz
  let P := odometerProfile d (percolationProbability d p * κ) ρ
  let y (n : ℕ) := scaledPosition d (o n) n
  let S (n : ℕ) (ψ : Space d → ℝ) := (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω, ψ (y n x)
  have spatial (ψ : Space d → ℝ) (hψ : Continuous ψ) (hk : HasCompactSupport ψ) :
      Tendsto (fun n => S n ψ) atTop (𝓝 (percolationProbability d p * ∫ X, ψ X)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    have hd0 : d ≠ 0 := by omega
    filter_upwards [hu, (tendsto_scale_atTop hd0).eventually
      (hvol ψ hψ hk C (ε / 2) (half_pos hε))] with n hn h
    have e := h (toEuclidean (o n)) hn.2.1
    rw [Real.rpow_neg (scale_nonneg d n), scale_rpow hd0] at e
    rw [Real.dist_eq]
    exact lt_of_le_of_lt e (half_lt_self hε)
  have hprod : Continuous (P * ⇑φ) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases h : x = 0
    · subst x
      have he : (P * ⇑φ) =ᶠ[𝓝 0] (fun _ => 0) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with X hX
        change φ X = 0 at hX
        simp [hX]
      exact continuousAt_const.congr he.symm
    · have hcont : ContinuousAt P x :=
        (continuousOn_odometerProfile hρ).continuousAt
          (isOpen_ne.mem_nhds h)
      exact hcont.mul φ.continuous.continuousAt
  have hmain := spatial _ hprod hc.mul_left
  have hbound := spatial (fun x => ‖φ x‖) φ.continuous.norm hc.norm
  let B := percolationProbability d p * (∫ x, ‖φ x‖) + 1
  have hB : 0 < B := by unfold B; positivity
  have hlt : ∀ᶠ n in atTop, S n (fun x => ‖φ x‖) < B :=
    hbound.eventually (gt_mem_nhds (lt_add_one _))
  have prof := (shape_of_isGoodEnvironment hd hκ.1 hlam hθ rfl hω C o u hu).2.2.2.2
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_ball 0
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ := ε / 2 / B
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [Metric.tendsto_nhds.mp hmain _ (half_pos hε), hlt, eventually_gt_atTop 0,
    prof (tsupport (⇑φ)) hc.isCompact hz δ hδ] with n hnear hnb hn he
  refine lt_of_le_of_lt (dist_triangle _ (S n (P * ⇑φ)) _) ?_
  refine lt_of_lt_of_eq (add_lt_add ?_ hnear) (add_halves ε)
  let D := clusterBall ω (o n) (r * scale d n)
  have reduce (F : Site d → ℝ) (hf : ∀ x, φ (y n x) = 0 → F x = 0) :
      (∑ᶠ x ∈ infiniteCluster ω, F x) = ∑ x ∈ D, F x := by
    refine finsum_mem_eq_sum_of_subset _ ?_ (coe_clusterBall_subset _ _)
    intro x hx
    have hmem : y n x ∈ tsupport (⇑φ) :=
      subset_tsupport _ (show φ (y n x) ≠ 0 from fun e => hx.2 (hf x e))
    have h := mem_ball_zero_iff.mp (hr hmem)
    dsimp [y] at h
    rw [norm_scaledPosition, div_lt_iff₀ (scale_pos d hn)] at h
    exact mem_clusterBall.mpr ⟨hx.1, h⟩
  have hh : δ * S n (fun x => ‖φ x‖) < ε / 2 := by
    refine (mul_lt_mul_of_pos_left hnb hδ).trans_eq ?_
    exact div_mul_cancel₀ _ hB.ne'
  refine lt_of_le_of_lt ?_ hh
  change dist ((n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
    ((u n x : ℝ) / scale d n ^ 2) * φ (y n x)) _ ≤ _
  dsimp only [S, Pi.mul_apply]
  rw [reduce _ (fun x hx => by rw [hx, mul_zero]), reduce _ (fun x hx => by rw [hx, mul_zero]),
    reduce _ (fun x hx => by rw [hx, norm_zero]), Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), mul_left_comm δ,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← sub_mul, abs_mul, Real.norm_eq_abs]
  by_cases h : φ (y n x) = 0
  · simp [h]
  exact mul_le_mul_of_nonneg_right
    (he x (mem_clusterBall.mp hx).1 (subset_tsupport _ h)).le (abs_nonneg _)

end SandpileIntegration
