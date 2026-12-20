import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # The law of the relative radius

Section 4 of *Where and when does a typical toppling occur?* samples a point with
relative radius `√U₁ U₂^(1/d)`. We work on the product of two Lebesgue unit
intervals. The two substitutions below give the law for nonnegative measurable
tests by Tonelli, including the singularity at the origin. The spatial convergence
of the discrete toppling record is a separate problem. -/

open MeasureTheory Set
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace SandpileIntegration.Radial

/-- One uniform random variable on the unit interval. -/
def uniform : Measure ℝ := volume.restrict (Ioc 0 1)

@[instance]
theorem uniform_prob : IsProbabilityMeasure uniform where
  measure_univ := by simp [uniform, Real.volume_Ioc]

/-- The two independent uniforms in the sampling construction. -/
def square : Measure (ℝ × ℝ) := uniform.prod uniform

@[instance]
theorem square_prob : IsProbabilityMeasure square := by unfold square; infer_instance

/-- Current-radius units in dimension `d`. -/
def radius (d : ℕ) (u : ℝ × ℝ) : ℝ :=
  Real.sqrt u.1 * u.2 ^ (1 / (d : ℝ))

theorem measurable_radius (d : ℕ) : Measurable (radius d) := by
  unfold radius
  fun_prop

/-- Substitution `y = (z/s)^d`. The open left endpoint avoids dividing by zero. -/
private theorem scaled_root (d : ℕ) (hd : 0 < d) {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y in Ioc (0 : ℝ) 1, f (s * y ^ (1 / (d : ℝ)))) =
      ∫⁻ z in Ioc (0 : ℝ) s, ENNReal.ofReal ((d : ℝ) * z ^ (d - 1) / s ^ d) * f z := by
  let g (z : ℝ) := z ^ d / s ^ d
  have im : g '' Ioc 0 s = Ioc 0 1 := by
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hzs⟩, rfl⟩
      exact ⟨div_pos (pow_pos hz d) (pow_pos hs d),
        (div_le_one (pow_pos hs d)).mpr (pow_le_pow_left₀ hz.le hzs d)⟩
    · rintro ⟨hy, hy1⟩
      refine ⟨s * y ^ (d : ℝ)⁻¹, ⟨mul_pos hs (Real.rpow_pos_of_pos hy _), ?_⟩, ?_⟩
      · exact mul_le_of_le_one_right hs.le (Real.rpow_le_one hy.le hy1 (by positivity))
      · unfold g
        rw [mul_pow, Real.rpow_inv_natCast_pow hy.le hd.ne', mul_comm, mul_div_cancel_right₀ _ (pow_pos hs d).ne']
  have der : ∀ z ∈ Ioc 0 s, HasDerivWithinAt g ((d : ℝ) * z ^ (d - 1) / s ^ d) (Ioc 0 s) z :=
    fun z _ ↦ ((hasDerivAt_pow d z).div_const _).hasDerivWithinAt
  have mono : MonotoneOn g (Ioc 0 s) :=
    fun _ hx _ _ hxy ↦ div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1.le hxy d) (pow_pos hs d).le
  rw [← im, lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioc der mono]
  refine setLIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
  dsimp only [g]
  rw [← div_pow, one_div, Real.pow_rpow_inv_natCast (div_pos hz.1 hs).le hd.ne',
    mul_div_cancel₀ _ hs.ne']

private theorem sqrt_change (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioc (0 : ℝ) 1, f (Real.sqrt x)) =
      ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * s) * f s := by
  simpa only [one_mul, one_pow, div_one, Nat.cast_ofNat, Real.sqrt_eq_rpow,
    show (2 : ℕ) - 1 = 1 by rfl, pow_one] using scaled_root 2 (by decide) zero_lt_one f

/-- Integrating the mixture density in the sampling variable. -/
def shell (d : ℕ) (z s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * s) * ENNReal.ofReal ((d : ℝ) * z ^ (d - 1) / s ^ d)

private theorem triangle_swap (d : ℕ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ z in Ioc (0 : ℝ) s, shell d z s * f z) =
      ∫⁻ z in Ioc (0 : ℝ) 1, (∫⁻ s in Icc z 1, shell d z s) * f z := by
  let G (s z : ℝ) : ℝ≥0∞ := (Iic s).indicator (fun z ↦ shell d z s * f z) z
  have mg : Measurable (Function.uncurry G) := by
    let A : Set (ℝ × ℝ) := {u | u.2 ≤ u.1}
    have ha : MeasurableSet A := measurableSet_le measurable_snd measurable_fst
    have hm : Measurable (fun u : ℝ × ℝ ↦ shell d u.2 u.1 * f u.2) := by
      unfold shell
      fun_prop
    convert hm.indicator ha using 1
    funext u
    simp [A, G, indicator, Function.uncurry]
  have hrow : ∀ s ∈ Ioc (0 : ℝ) 1, (∫⁻ z in Ioc (0 : ℝ) s, shell d z s * f z) =
      ∫⁻ z in Ioc (0 : ℝ) 1, G s z := by
    intro s hs
    unfold G
    rw [lintegral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      Iic_inter_Ioc_of_le hs.2]
  rw [setLIntegral_congr_fun measurableSet_Ioc hrow,
    lintegral_lintegral_swap (f := G) mg.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
  have eq : (fun s ↦ G s z) = (Ici z).indicator (fun s ↦ shell d z s * f z) := by
    funext s
    simp [G, indicator]
  have sub : Ici z ∩ Ioc 0 1 = Icc z 1 := by
    ext s
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hz.1.trans_le h.1, h.2⟩⟩
  have hms : Measurable (shell d z) := by unfold shell; fun_prop
  rw [eq, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    sub, lintegral_mul_const _ hms]

/-- Two changes of variables turn the two independent uniform draws into the
mixed shell density from Section 4. -/
theorem mixture (d : ℕ) (hd : 2 ≤ d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f (radius d u) ∂square) =
      ∫⁻ z in Ioc (0 : ℝ) 1, (∫⁻ s in Icc z 1, shell d z s) * f z := by
  unfold square
  rw [lintegral_prod (fun u ↦ f (radius d u)) (hf.comp (measurable_radius d)).aemeasurable]
  unfold uniform radius
  rw [sqrt_change (fun s ↦ ∫⁻ y in Ioc (0 : ℝ) 1, f (s * y ^ (1 / (d : ℝ)))),
    ← triangle_swap d hf]
  refine setLIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  rw [scaled_root d (by omega) hs.1, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [shell, mul_assoc]

/-- The formula for the density on the interval `(0,1]`. -/
def density (d : ℕ) (z : ℝ) : ℝ :=
  2 * d * z ^ (d - 1) * ∫ s in z..1, s ^ (1 - (d : ℝ))

private theorem shell_integral (d : ℕ) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    (∫⁻ s in Icc z 1, shell d z s) = ENNReal.ofReal (density d z) := by
  have hc : ContinuousOn (fun s : ℝ ↦ s ^ (1 - (d : ℝ))) (Icc z 1) := by
    refine continuousOn_id.rpow_const (fun s hs ↦ Or.inl ?_)
    exact (hz.1.trans_le hs.1).ne'
  have hn : 0 ≤ᵐ[volume.restrict (Icc z 1)] (fun s : ℝ ↦ s ^ (1 - (d : ℝ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact Real.rpow_nonneg (hz.1.trans_le hs.1).le _
  unfold density
  rw [intervalIntegral.integral_of_le hz.2, ← integral_Icc_eq_integral_Ioc,
    ENNReal.ofReal_mul (by have := hz.1; positivity),
    ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc hn,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
  have hsp := hz.1.trans_le hs.1
  unfold shell
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by have := hz.1; positivity),
    Real.rpow_sub hsp, Real.rpow_one, Real.rpow_natCast]
  congr 1
  ring

/-- The nonnegative test formulation includes normalization and arbitrary
events. No continuity of the test is required. -/
theorem radius_test (d : ℕ) (hd : 2 ≤ d) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f (radius d u) ∂square) =
      ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (density d z) * f z := by
  rw [mixture d hd hf]
  refine setLIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
  rw [shell_integral d hz]

/-- The product distribution has precisely the density in Section 4. -/
theorem radius_law (d : ℕ) (hd : 2 ≤ d) :
    square.map (radius d) = uniform.withDensity (fun z ↦ ENNReal.ofReal (density d z)) := by
  ext A hA
  rw [withDensity_apply _ hA, ← lintegral_indicator_one hA,
    lintegral_map (measurable_one.indicator hA) (measurable_radius d),
    radius_test d hd (measurable_one.indicator hA)]
  unfold uniform
  rw [← lintegral_indicator hA]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ A <;> simp [hz]

theorem density_total (d : ℕ) (hd : 2 ≤ d) :
    (∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (density d z)) = 1 := by
  simpa using (radius_test d hd (f := fun _ ↦ 1) measurable_const).symm

/-- In the plane the density reduces to `-4 z log z`. -/
theorem density_two {z : ℝ} (hz : 0 < z) : density 2 z = -4 * z * Real.log z := by
  have he : 1 - ((2 : ℕ) : ℝ) = -1 := by norm_num
  unfold density
  simp only [he, Real.rpow_neg_one, integral_inv_of_pos hz zero_lt_one, one_div, Real.log_inv,
    show (2 : ℕ) - 1 = 1 by rfl, pow_one]
  push_cast
  ring

/-- Almost surely, the square of the planar radius is the product of the
two original draws on the very same probability space. -/
theorem planar_square :
    (fun u ↦ (radius 2 u) ^ 2) =ᵐ[square] (fun u ↦ u.1 * u.2) := by
  unfold square uniform
  have h : MeasurableSet {u : ℝ × ℝ | (radius 2 u) ^ 2 = u.1 * u.2} := by
    exact measurableSet_eq_fun ((measurable_radius 2).pow_const _) (measurable_fst.mul measurable_snd)
  apply (Measure.ae_prod_iff_ae_ae h).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  simp only [radius, Nat.cast_ofNat, ← Real.sqrt_eq_rpow, mul_pow, Real.sq_sqrt hx.1.le,
    Real.sq_sqrt hy.1.le]

/-- The density of the squared radius is `-log` on the unit interval. -/
theorem planar_test {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u, f (radius 2 u ^ 2) ∂square) =
      ∫⁻ y in Ioc (0 : ℝ) 1, ENNReal.ofReal (-Real.log y) * f y := by
  let g (z : ℝ) := f (z ^ 2)
  have hg : Measurable g := hf.comp (measurable_id.pow_const (2 : ℕ))
  change (∫⁻ u, g (radius 2 u) ∂square) = _
  rw [radius_test 2 le_rfl hg]
  have sub := sqrt_change (fun z ↦ ENNReal.ofReal (-Real.log (z ^ 2)) * f (z ^ 2))
  refine Eq.trans ?_ (Eq.trans sub.symm ?_)
  · refine setLIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    unfold g
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by have := hz.1; positivity), density_two hz.1,
      Real.log_pow]
    push_cast
    ring_nf
  · exact setLIntegral_congr_fun measurableSet_Ioc (fun y hy ↦ by rw [Real.sq_sqrt hy.1.le])

theorem planar_law :
    square.map (fun u ↦ (radius 2 u) ^ 2) =
      uniform.withDensity (fun z ↦ ENNReal.ofReal (-Real.log z)) := by
  ext A hA
  rw [withDensity_apply _ hA, ← lintegral_indicator_one hA,
    lintegral_map (measurable_one.indicator hA) ((measurable_radius 2).pow_const (2 : ℕ)),
    planar_test (measurable_one.indicator hA)]
  unfold uniform
  rw [← lintegral_indicator hA]
  apply lintegral_congr
  intro z
  by_cases hz : z ∈ A <;> simp [hz]

theorem uniform_product_law :
    square.map (fun u ↦ u.1 * u.2) =
      uniform.withDensity (fun z ↦ ENNReal.ofReal (-Real.log z)) := by
  exact (Measure.map_congr planar_square).symm.trans planar_law

/-- Cumulative mass for a squared radius in the plane, including 0 and 1. -/
theorem planar_cdf {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    square {u | (radius 2 u) ^ 2 ≤ w} = ENNReal.ofReal (w - w * Real.log w) := by
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 w)] (fun x ↦ -Real.log x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact neg_nonneg.mpr (Real.log_nonpos hx.1.le (hx.2.trans hw.2))
  have hi : IntegrableOn (fun x ↦ -Real.log x) (Ioc 0 w) :=
    (intervalIntegral.intervalIntegrable_log' (a := 0) (b := w)).1.neg
  have hm : Measurable (fun u ↦ (radius 2 u) ^ 2) := (measurable_radius 2).pow_const _
  change square ((fun u ↦ (radius 2 u) ^ 2) ⁻¹' Iic w) = _
  rw [← Measure.map_apply hm measurableSet_Iic, planar_law,
    withDensity_apply _ measurableSet_Iic]
  unfold uniform
  rw [Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioc_of_le hw.2,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, integral_neg,
    ← intervalIntegral.integral_of_le hw.1, integral_log]
  congr 1
  ring

theorem radius_mem (d : ℕ) {u : ℝ × ℝ} (hu : u ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1) :
    radius d u ∈ Ioc (0 : ℝ) 1 := by
  have h := hu.1
  have h' := hu.2
  exact ⟨mul_pos (Real.sqrt_pos_of_pos h.1) (Real.rpow_pos_of_pos h'.1 _),
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_one.mpr h.2)
      (Real.rpow_nonneg h'.1.le _)).trans (by
        rw [one_mul]
        exact Real.rpow_le_one h'.1.le h'.2 (by positivity))⟩

theorem square_support :
    ∀ᵐ u ∂square, u ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 := by
  unfold square uniform
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioc.prod measurableSet_Ioc)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact ⟨hx, hy⟩

theorem cdf_mono (d : ℕ) : Monotone (fun z : ℝ ↦ square {u | radius d u ≤ z}) :=
  fun _ _ h ↦ measure_mono (fun _ hx ↦ le_trans hx h)

theorem cdf_zero (d : ℕ) : square {u | radius d u ≤ 0} = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [square_support] with u hu
  exact (radius_mem d hu).1.not_ge

theorem cdf_one (d : ℕ) : square {u | radius d u ≤ 1} = 1 := by
  refine (measure_congr (t := univ) ?_).trans (measure_univ (μ := square))
  filter_upwards [square_support] with u hu
  exact propext ⟨fun _ ↦ mem_univ u, fun _ ↦ (radius_mem d hu).2⟩

private theorem uniform_power {a : ℝ} (ha : 0 ≤ a) :
    (∫ x, x ^ a ∂uniform) = 1 / (a + 1) := by
  unfold uniform
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    integral_rpow (Or.inl (by linarith : -1 < a)), Real.one_rpow,
    Real.zero_rpow (by positivity : a + 1 ≠ 0), sub_zero]

/-- The factor `g_s` in the mixed moment theorem of Section 5. -/
theorem moment (d : ℕ) (hd : 2 ≤ d) {s : ℝ} (hs : 0 ≤ s) :
    (∫ u, radius d u ^ s ∂square) = 2 * d / ((2 + s) * (d + s)) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  calc
    _ = ∫ u, (u.1 ^ (1 / (2 : ℝ) * s)) * (u.2 ^ (1 / (d : ℝ) * s)) ∂square := by
      refine integral_congr_ae ?_
      filter_upwards [square_support] with u hu
      rw [radius, Real.sqrt_eq_rpow, Real.mul_rpow (Real.rpow_nonneg hu.1.1.le _)
        (Real.rpow_nonneg hu.2.1.le _), ← Real.rpow_mul hu.1.1.le, ← Real.rpow_mul hu.2.1.le]
    _ = _ := by
      unfold square
      rw [integral_prod_mul (fun x : ℝ ↦ x ^ (1 / (2 : ℝ) * s))
        (fun y : ℝ ↦ y ^ (1 / (d : ℝ) * s)), uniform_power (by positivity),
        uniform_power (by positivity)]
      field_simp
      ring

/-- Rescaling the radial derivative kernel, uniformly for positive `B`.
The variable `z` measures distance in units of `B`. -/
private theorem derivative_scale (d : ℕ) {z B : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) (hB : 0 < B) :
    (∫ r in B * z..B, r ^ (1 - (d : ℝ))) =
      B * (B / B ^ d * ∫ s in z..1, s ^ (1 - (d : ℝ))) := by
  have eq := intervalIntegral.smul_integral_comp_mul_left
    (a := z) (b := 1) (fun r : ℝ ↦ r ^ (1 - (d : ℝ))) B
  rw [mul_one, smul_eq_mul] at eq
  rw [← eq, ← intervalIntegral.integral_const_mul (B / B ^ d)]
  congr 1
  refine intervalIntegral.integral_congr_Ioo_of_le hz.2 fun s hs ↦ ?_
  have hsp := hz.1.trans hs.1
  rw [Real.mul_rpow hB.le hsp.le, Real.rpow_sub hB, Real.rpow_one, Real.rpow_natCast]

/-- Divide the shell contribution of the spatial derivative by its total
mass. The radius, cluster density, unit ball volume and diffusivity cancel. -/
theorem normalized_shell (d : ℕ) (hd : 2 ≤ d) {z B θ ω κ : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1)
    (hB : 0 < B) (hθ : 0 < θ) (hω : 0 < ω) (hκ : 0 < κ) :
    (d * ω * B ^ d * z ^ (d - 1)) *
      (θ / (d * ω * (θ * κ)) * ∫ r in B * z..B, r ^ (1 - (d : ℝ))) /
      (B ^ 2 / (2 * d * κ)) = density d z := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [derivative_scale d hz hB, density]
  field_simp

/-- The time variable obtained from the third independent uniform draw. -/
def time (d : ℕ) (u : ℝ) : ℝ := u ^ ((d : ℝ) / (d + 2))

theorem time_cdf (d : ℕ) (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    uniform {u | time d u ≤ t} = ENNReal.ofReal (t ^ (1 + 2 / (d : ℝ))) := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he : (d : ℝ) / (d + 2) = (1 + 2 / (d : ℝ))⁻¹ := by field_simp
  have ha : 0 < 1 + 2 / (d : ℝ) := by positivity
  have h1 := Real.rpow_le_one ht.1 ht.2 ha.le
  have hset : {u | time d u ≤ t} ∩ Ioc 0 1 = Ioc 0 (t ^ (1 + 2 / (d : ℝ))) := by
    ext x
    have hu (hx : 0 < x) : time d x ≤ t ↔ x ≤ t ^ (1 + 2 / (d : ℝ)) := by
      rw [time, he, Real.rpow_inv_le_iff_of_pos hx.le ht.1 ha]
    exact ⟨fun h ↦ ⟨h.2.1, (hu h.2.1).mp h.1⟩,
      fun h ↦ ⟨(hu h.1).mpr h.2, h.1, h.2.trans h1⟩⟩
  rw [uniform, Measure.restrict_apply' measurableSet_Ioc, hset, Real.volume_Ioc, sub_zero]

/-- In the limiting sampling construction, the time fraction is independent
of the radius. This formula applies to every Borel radius event. -/
theorem joint_rectangle (d : ℕ) (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (uniform.prod square) {u | time d u.1 ≤ t ∧ radius d u.2 ∈ A} =
      ENNReal.ofReal (t ^ (1 + 2 / (d : ℝ))) *
        ∫⁻ z in A, ENNReal.ofReal (density d z) ∂uniform := by
  change (uniform.prod square) ({x | time d x ≤ t} ×ˢ (radius d ⁻¹' A)) = _
  rw [Measure.prod_prod, time_cdf d hd ht, ← Measure.map_apply (measurable_radius d) hA,
    radius_law d hd, withDensity_apply _ hA]

theorem density_nonneg (d : ℕ) {z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    0 ≤ density d z := by
  refine mul_nonneg (by have := hz.1; positivity) (intervalIntegral.integral_nonneg hz.2 ?_)
  exact fun s hs ↦ Real.rpow_nonneg (hz.1.trans_le hs.1).le _

theorem density_aemeasurable (d : ℕ) :
    AEMeasurable (fun z ↦ ENNReal.ofReal (density d z)) uniform := by
  let K (z s : ℝ) := (Icc z 1).indicator (shell d z) s
  have hm : Measurable (Function.uncurry K) := by
    let A : Set (ℝ × ℝ) := {u | u.1 ≤ u.2 ∧ u.2 ≤ 1}
    have ha : MeasurableSet A := (measurableSet_le measurable_fst measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
    have h : Measurable (fun u : ℝ × ℝ ↦ shell d u.1 u.2) := by unfold shell; fun_prop
    convert h.indicator ha using 1
    funext u
    simp [A, K, indicator, Function.uncurry]
  have hi : Measurable (fun z ↦ ∫⁻ s, K z s) := hm.lintegral_prod_right
  refine hi.aemeasurable.congr ?_
  unfold uniform
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  dsimp only [K]
  rw [lintegral_indicator measurableSet_Icc, shell_integral d hz]

/-- Integration against the relative-radius model in the language of bounded
continuous test functions used for weak convergence. -/
theorem integral_radius_test (d : ℕ) (hd : 2 ≤ d) (f : ℝ →ᵇ ℝ) :
    (∫ u, f (radius d u) ∂square) = ∫ z in Ioc (0 : ℝ) 1, density d z * f z := by
  have h := integral_map_of_stronglyMeasurable (μ := square) (measurable_radius d)
    f.continuous.stronglyMeasurable
  rw [← h, radius_law d hd, integral_withDensity_eq_integral_toReal_smul₀
    (density_aemeasurable d) (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  unfold uniform
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  rw [smul_eq_mul, ENNReal.toReal_ofReal (density_nonneg d hz)]

end SandpileIntegration.Radial
