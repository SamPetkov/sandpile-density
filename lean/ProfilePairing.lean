import ProfileDerivative
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time disintegration of the cumulative toppling profile

For a fixed terminal time, the Green difference killed at a slightly
larger radius bounds the derivative throughout the interval. Its finite
integral permits Fubini even for tests meeting the pole. Only the single
point at the pole is discarded from the continuum integral.
-/

open MeasureTheory SandpileBall Filter Topology BoundedContinuousFunction

namespace SandpileIntegration

variable {d : ℕ}

private noncomputable def greenSlice (a B : ℝ) (X : Space d) : ℝ :=
  if ‖X‖ < B then fundamentalSolution d a ‖X‖ - fundamentalSolution d a B else 0

private theorem abs_greenSlice_le (hd : 2 ≤ d) {a B C : ℝ} (ha : 0 < a) (hBC : B ≤ C)
    {X : Space d} (hX : X ≠ 0) : |greenSlice a B X| ≤ greenSlice a C X := by
  have hr := norm_pos_iff.mpr hX
  have hΓ := antitoneOn_fundamentalSolution hd ha
  unfold greenSlice
  by_cases hx : ‖X‖ < B
  · have hb := hr.trans hx
    rw [ite_eq_left hx, ite_eq_left (hx.trans_le hBC),
      abs_of_nonneg (sub_nonneg.mpr (hΓ hr hb hx.le))]
    exact sub_le_sub_left (hΓ hb (hb.trans_le hBC) hBC) _
  · rw [ite_eq_right hx, abs_zero]
    split
    · rename_i h
      exact sub_nonneg.mpr (hΓ hr (hr.trans h) h.le)
    · exact le_rfl

private theorem integrable_greenSlice (hd : 2 ≤ d) {a B : ℝ} (ha : 0 < a) (hB : 0 < B) :
    Integrable (greenSlice (d := d) a B) := by
  have h := integral_green_difference hd zero_lt_one ha hB
  rw [one_mul, one_mul] at h
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  by_contra hn
  unfold greenSlice at hn
  rw [integral_undef hn] at h
  exact (ne_of_lt (by positivity : 0 < B ^ 2 / (2 * d * a))) h

private theorem integrable_slice_product (hd : 2 ≤ d) {a ρ t : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (ht : 0 ≤ t) (φ : Space d →ᵇ ℝ) :
    Integrable (Function.uncurry (fun v : ℝ => fun X : Space d =>
      greenSlice a (ballRadius d ρ * v ^ (1 / (d : ℝ))) X * φ X))
      ((volume.restrict (Set.Ioc 0 t)).prod volume) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let B : ℝ → ℝ := fun v => ballRadius d ρ * v ^ (1 / (d : ℝ))
  have hb : 0 < ballRadius d ρ := ballRadius_pos hρ
  have hB : Continuous B := continuous_const.mul (Real.continuous_rpow_const (by positivity))
  have hBt : 0 < B (t+1) := mul_pos hb (Real.rpow_pos_of_pos (by linarith) _)
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 t)
  let G := fun z : ℝ × Space d => greenSlice a (B z.1) z.2
  have hG : Measurable G := by
    refine Measurable.ite (measurableSet_lt measurable_snd.norm
      (hB.measurable.comp measurable_fst)) ?_ measurable_const
    exact (measurable_fundamentalSolution.comp measurable_snd.norm).sub
      (measurable_fundamentalSolution.comp (hB.measurable.comp measurable_fst))
  have hprod : Integrable G (μ.prod volume) := by
    refine ((integrable_greenSlice hd ha hBt).comp_snd μ).mono' hG.aestronglyMeasurable ?_
    have htmem : ∀ᵐ v ∂μ, v ∈ Set.Ioc 0 t := ae_restrict_mem measurableSet_Ioc
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae htmem,
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (0 : Space d))] with z hz hz'
    have hBz : B z.1 ≤ B (t+1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.1.le
        (hz.2.trans (le_add_of_nonneg_right zero_le_one)) (by positivity)) hb.le
    rw [Real.norm_eq_abs]
    exact abs_greenSlice_le hd ha hBz hz'
  exact hprod.mul_bdd (φ.continuous.comp continuous_snd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => φ.norm_coe_le_norm z.2)

/-- The time-dependent spatial pairing is integrable on every finite interval
starting at zero. -/
theorem integrable_profile_pairing (hd : 2 ≤ d) {θ κ ρ t : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (hρ : 0 < ρ) (ht : 0 ≤ t) (φ : Space d →ᵇ ℝ) :
    IntervalIntegrable (fun v : ℝ => θ * ∫ X : Space d,
      (if ‖X‖ < ballRadius d ρ * v ^ (1 / (d : ℝ)) then
        fundamentalSolution d (θ * κ) ‖X‖ -
          fundamentalSolution d (θ * κ) (ballRadius d ρ * v ^ (1 / (d : ℝ))) else 0) * φ X)
      volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  exact ((integrable_slice_product hd (mul_pos hθ hκ) hρ ht φ).integral_prod_left.const_mul θ)

/-- The limiting cumulative count against any bounded continuous test in
terminal units is the integral of the spatial Green difference over time. -/
theorem profile_pairing (hd : 2 ≤ d) {θ κ ρ t : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (hρ : 0 < ρ) (ht : 0 ≤ t) (φ : Space d →ᵇ ℝ) :
    t ^ (1 + 2 / (d : ℝ)) * (θ * ∫ X, odometerProfile d (θ * κ) ρ X *
      φ (t ^ (1 / (d : ℝ)) • X)) =
      ∫ v in (0 : ℝ)..t, θ * ∫ X : Space d,
        (if ‖X‖ < ballRadius d ρ * v ^ (1 / (d : ℝ)) then
          fundamentalSolution d (θ * κ) ‖X‖ -
            fundamentalSolution d (θ * κ) (ballRadius d ρ * v ^ (1 / (d : ℝ))) else 0) * φ X := by
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have ha := mul_pos hθ hκ
  have hswap := integral_integral_swap (integrable_slice_product hd ha hρ ht φ)
  unfold greenSlice at hswap
  have he := integral_time_profile_mul hd (θ * κ) ρ ht φ
  rw [mul_left_comm, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_of_le ht, hswap]
  refine congrArg (θ * ·) ?_
  conv_lhs =>
    enter [2, 2, X]
    rw [mul_comm]
  rw [← he]
  refine integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume (0 : Space d)] with X hX
  rw [mul_comm, ← integral_deriv_time_profile_eq hd ha hρ ht hX,
    ← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_of_le ht]
  refine intervalIntegral.integral_congr_Ioo_of_le ht fun v hv => ?_
  rw [(hasDerivAt_time_profile hd ha hρ hv.1 hX).deriv]

end SandpileIntegration
