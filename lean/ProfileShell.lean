import ProfilePairing
import UniformRadius

/-!
# Relative position of a toppling at a given time

Polar disintegration of the Green difference separates the angular
distribution from the relative radius. The angle has normalized sphere
measure. The radial law is realized on two independent uniform draws.
-/

open MeasureTheory SandpileBall Filter Topology BoundedContinuousFunction Metric Set

namespace SandpileIntegration

variable {d : ℕ}

/-- Surface measure on the unit sphere, normalized by its total mass. -/
noncomputable def uniformDirection (d : ℕ) : Measure (sphere (0 : Space d) 1) :=
  ((volume : Measure (Space d)).toSphere univ)⁻¹ • (volume : Measure (Space d)).toSphere

private theorem sphere_area (d : ℕ) :
    (volume : Measure (Space d)).toSphere.real univ = d * unitBallVolume d := by
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  rfl

theorem uniformDirection_prob (hd : 2 ≤ d) : IsProbabilityMeasure (uniformDirection d) where
  measure_univ := by
    have hpos : 0 < (volume : Measure (Space d)).toSphere.real univ := by
      rw [sphere_area]
      have hw := unitBallVolume_pos d
      have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      positivity
    have hne := (ENNReal.toReal_pos_iff.mp hpos).1
    rw [uniformDirection, Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hne.ne'
      (measure_ne_top _ _)]

private theorem polar_integral (hd : 2 ≤ d) {f : Space d → ℝ} (hf : Integrable f) :
    (∫ X, f X) = ∫ D : sphere (0 : Space d) 1,
      (∫ r in Ioi (0 : ℝ), r ^ (d - 1) * f (r • (D : Space d)))
        ∂(volume : Measure (Space d)).toSphere := by
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let μ : Measure (Space d) := volume
  let H := homeomorphUnitSphereProd (Space d)
  let g := fun z : sphere (0 : Space d) 1 × Ioi (0 : ℝ) => f (H.symm z).1
  have he : g ∘ H = (fun X : ({0}ᶜ : Set (Space d)) => f X.1) := by
    funext X
    simp [g]
  have hm := μ.measurePreserving_homeomorphUnitSphereProd
  have hg := (hm.integrable_comp_emb H.measurableEmbedding (g := g)).mp
    (by rw [he]; exact (integrableOn_iff_comap_subtypeVal
      (measurableSet_singleton _).compl).mp hf.integrableOn)
  have hc := hm.integral_comp H.measurableEmbedding g
  change (∫ X : ({0}ᶜ : Set (Space d)), (g ∘ H) X ∂μ.comap (↑)) = _ at hc
  rw [he, integral_subtype_comap (measurableSet_singleton _).compl f,
    restrict_compl_singleton, integral_prod g hg] at hc
  refine hc.trans (integral_congr_ae (Filter.Eventually.of_forall fun D => ?_))
  simp only [g, H, homeomorphUnitSphereProd_symm_apply_coe,
    Measure.volumeIoiPow, ENNReal.ofReal, finrank_euclideanSpace_fin]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi
      (fun r : ℝ => Real.toNNReal (r ^ (d - 1)) • f (r • (D : Space d)))]
  · refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.out.le _), smul_eq_mul]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- The spatial Green difference weighted by the cluster density, in a form
suitable for the one-dimensional substitution. -/
private theorem scaled_green (hd : 2 ≤ d) {θ κ B z : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ) (hB : 0 < B) (hz : z ∈ Ioc (0 : ℝ) 1) :
    θ * (fundamentalSolution d (θ * κ) (B * z) - fundamentalSolution d (θ * κ) B) =
      θ / (d * unitBallVolume d * (θ * κ)) * ∫ r in B * z..B, r ^ (1 - (d : ℝ)) := by
  have hz' := mul_pos hB hz.1
  have hle := mul_le_of_le_one_right hB.le hz.2
  rw [green_difference_eq_integral hd (mul_pos hθ hκ) hz' hle,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le hle fun s hs => ?_
  have hsp := hz'.trans hs.1
  rw [show (1 : ℝ) - d = -((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring,
    Real.rpow_neg hsp.le, Real.rpow_natCast]
  ring

private theorem ray_at_unit_scale (hd : 2 ≤ d) {θ κ B z : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (hB : 0 < B) (hz : z ∈ Ioc (0 : ℝ) 1) :
    θ * (B * ((B * z) ^ (d - 1) *
      (fundamentalSolution d (θ * κ) (B * z) - fundamentalSolution d (θ * κ) B))) =
    B ^ 2 / (2 * d * κ) * (d * unitBallVolume d)⁻¹ * Radial.density d z := by
  have hw := unitBallVolume_pos d
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have he := Radial.normalized_shell d hd hz hB hθ hw hκ
  rw [← scaled_green hd hθ hκ hB hz] at he
  rw [← he, mul_pow, show B ^ d = B ^ (d - 1) * B by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
  field_simp

private theorem integral_ray (hd : 2 ≤ d) {θ κ B : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (hB : 0 < B) (φ : Space d →ᵇ ℝ) (D : sphere (0 : Space d) 1) :
    θ * (∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
      ((if ‖r • (D : Space d)‖ < B then fundamentalSolution d (θ * κ) ‖r • (D : Space d)‖ -
        fundamentalSolution d (θ * κ) B else 0) * φ (B⁻¹ • r • (D : Space d)))) =
      B ^ 2 / (2 * d * κ) * (d * unitBallVolume d)⁻¹ *
        ∫ u, φ (Radial.radius d u • (D : Space d)) ∂Radial.square := by
  let f := φ.compContinuous ⟨fun z : ℝ => z • (D : Space d), by fun_prop⟩
  let F : ℝ → ℝ := fun r => r ^ (d - 1) *
      ((fundamentalSolution d (θ * κ) r - fundamentalSolution d (θ * κ) B) *
        φ (B⁻¹ • r • (D : Space d)))
  have hD : ‖(D : Space d)‖ = 1 := by simp
  have hi : (∫ r in Ioi (0 : ℝ), r ^ (d - 1) *
      ((if ‖r • (D : Space d)‖ < B then fundamentalSolution d (θ * κ) ‖r • (D : Space d)‖ -
        fundamentalSolution d (θ * κ) B else 0) * φ (B⁻¹ • r • (D : Space d)))) =
      ∫ r in Ioi (0 : ℝ), (Iio B).indicator F r := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr' : 0 < r := hr
    rw [norm_smul, hD, Real.norm_eq_abs, abs_of_pos hr', mul_one]
    by_cases h : r < B
    · rw [ite_eq_left h, Set.indicator_of_mem (show r ∈ Iio B from h)]
    · rw [ite_eq_right h, zero_mul, mul_zero, Set.indicator_of_notMem
        (show r ∉ Iio B from h)]
  have hs := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) F B
  rw [mul_zero, mul_one, smul_eq_mul] at hs
  rw [hi, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hB.le, ← hs]
  change _ = _ * (∫ u, f (Radial.radius d u) ∂Radial.square)
  rw [Radial.integral_radius_test d hd f, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun z hz => ?_
  change θ * (B * F (B * z)) = _ * (Radial.density d z * φ (z • (D : Space d)))
  unfold F
  rw [mul_smul, inv_smul_smul₀ hB.ne', ← mul_assoc ((B * z) ^ (d - 1)), ← mul_assoc B, ← mul_assoc θ,
    ray_at_unit_scale hd hθ hκ hB ⟨hz.1, hz.2.le⟩, ← mul_assoc _ (Radial.density d z)]

/-- Conditional spatial law in units of the instantaneous radius.
A normalized direction and two independent uniforms produce the position. -/
theorem profile_shell (hd : 2 ≤ d) {θ κ B : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (hB : 0 < B) (φ : Space d →ᵇ ℝ) :
    θ * (∫ X : Space d,
      (if ‖X‖ < B then fundamentalSolution d (θ * κ) ‖X‖ -
        fundamentalSolution d (θ * κ) B else 0) * φ (B⁻¹ • X)) =
      B ^ 2 / (2 * d * κ) * ∫ D : sphere (0 : Space d) 1,
        (∫ u, φ (Radial.radius d u • (D : Space d)) ∂Radial.square) ∂uniformDirection d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hg : Integrable fun X : Space d => if ‖X‖ < B then
      fundamentalSolution d (θ * κ) ‖X‖ - fundamentalSolution d (θ * κ) B else 0 := by
    have h := integral_green_difference hd hθ hκ hB
    by_contra hn
    rw [integral_undef hn, mul_zero] at h
    exact (ne_of_lt (by positivity : 0 < B ^ 2 / (2 * d * κ))) h
  have hf := hg.mul_bdd (φ.continuous.comp (continuous_const_smul B⁻¹)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => φ.norm_coe_le_norm (B⁻¹ • X))
  simp only [Function.comp_apply] at hf
  rw [polar_integral hd hf, uniformDirection, integral_smul_measure, ENNReal.toReal_inv,
    ← measureReal_def, sphere_area, smul_eq_mul, ← mul_assoc,
    ← integral_const_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun D => integral_ray hd hθ hκ hB φ D)

/-- The same law in terminal spatial units. The factor `B` retains
the dependence of position on addition time. -/
theorem profile_shell_scaled (hd : 2 ≤ d) {θ κ B : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (hB : 0 < B) (φ : Space d →ᵇ ℝ) :
    θ * (∫ X : Space d,
      (if ‖X‖ < B then fundamentalSolution d (θ * κ) ‖X‖ -
        fundamentalSolution d (θ * κ) B else 0) * φ X) =
      B ^ 2 / (2 * d * κ) * ∫ D : sphere (0 : Space d) 1,
        (∫ u, φ (B • Radial.radius d u • (D : Space d)) ∂Radial.square)
          ∂uniformDirection d := by
  let ψ := φ.compContinuous ⟨fun X : Space d => B • X, by fun_prop⟩
  have hψ (X : Space d) : ψ X = φ (B • X) := rfl
  have h := profile_shell hd hθ hκ hB ψ
  simp only [hψ, smul_inv_smul₀ hB.ne'] at h
  exact h

end SandpileIntegration
