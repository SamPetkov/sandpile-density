import ProfileShell

/-!
# Sampling a toppling in time and space

The change of variables from uniform time to the addition fraction absorbs
the area factor in the spatial law. Applying the formula on `(s,t]` also
covers the first interval starting at zero and the last ending at one.
-/

open MeasureTheory SandpileBall Filter Topology BoundedContinuousFunction Metric Set

namespace SandpileIntegration

variable {d : ℕ}

/-- Change from the uniform draw to the time fraction of an addition. -/
theorem integral_uniform_time (hd : 2 ≤ d) {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ≤ 1) (f : ℝ → ℝ) :
    (∫ w in {w : ℝ | Radial.time d w ∈ Ioc s t}, f (Radial.time d w) ∂Radial.uniform) =
      ∫ v in Ioc s t, (1 + 2 / (d : ℝ)) * v ^ (2 / (d : ℝ)) * f v := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  let a := 1 + 2 / (d : ℝ)
  let p := fun v : ℝ => v ^ a
  have ha : 0 < a := by unfold a; positivity
  have he : (d : ℝ) / (d + 2) = a⁻¹ := by unfold a; field_simp
  have inv (v : ℝ) (hv : v ∈ Ioc s t) : Radial.time d (p v) = v := by
    rw [Radial.time, he]
    exact Real.rpow_rpow_inv (hs.trans hv.1.le) ha.ne'
  have him : {w : ℝ | Radial.time d w ∈ Ioc s t} ∩ Ioc 0 1 = p '' Ioc s t := by
    ext w
    constructor
    · rintro ⟨hw, hw0, _⟩
      refine ⟨Radial.time d w, hw, ?_⟩
      unfold p
      rw [Radial.time, he, Real.rpow_inv_rpow hw0.le ha.ne']
    · rintro ⟨v, hv, rfl⟩
      have hv' := hs.trans_lt hv.1
      exact ⟨by simpa only [mem_ofPred_eq, inv v hv] using hv, Real.rpow_pos_of_pos hv' _,
        Real.rpow_le_one hv'.le (hv.2.trans ht) ha.le⟩
  have der : ∀ v ∈ Ioc s t, HasDerivWithinAt p (a * v ^ (2 / (d : ℝ))) (Ioc s t) v := by
    intro v hv
    have hv' := hs.trans_lt hv.1
    have hz : a - 1 = 2 / (d : ℝ) := by unfold a; ring
    simpa only [hz] using
      (Real.hasDerivAt_rpow_const (p := a) (Or.inl hv'.ne')).hasDerivWithinAt (s := Ioc s t)
  have mono : MonotoneOn p (Ioc s t) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow (hs.trans hx.1.le) hxy ha.le
  rw [Radial.uniform, Measure.restrict_restrict' measurableSet_Ioc, him,
    integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc der mono]
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  rw [smul_eq_mul, inv v hv]

/-- The spatial law, weighted by the probability of the time interval. -/
theorem profile_time (hd : 2 ≤ d) {θ κ ρ s t : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (hρ : 0 < ρ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (φ : Space d →ᵇ ℝ) :
    (∫ v in s..t, θ * ∫ X : Space d,
      (if ‖X‖ < ballRadius d ρ * v ^ (1 / (d : ℝ)) then
        fundamentalSolution d (θ * κ) ‖X‖ -
          fundamentalSolution d (θ * κ) (ballRadius d ρ * v ^ (1 / (d : ℝ))) else 0) * φ X) =
      ballRadius d ρ ^ 2 / (2 * (d + 2) * κ) *
        ∫ w in {w : ℝ | Radial.time d w ∈ Ioc s t},
          (∫ D : sphere (0 : Space d) 1,
            (∫ u, φ ((ballRadius d ρ * Radial.time d w ^ (1 / (d : ℝ))) •
              Radial.radius d u • (D : Space d)) ∂Radial.square) ∂uniformDirection d)
          ∂Radial.uniform := by
  let f := fun v : ℝ => ∫ D : sphere (0 : Space d) 1,
    (∫ u, φ ((ballRadius d ρ * v ^ (1 / (d : ℝ))) •
      Radial.radius d u • (D : Space d)) ∂Radial.square) ∂uniformDirection d
  rw [intervalIntegral.integral_of_le hst, integral_uniform_time hd hs ht f, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hv' := hs.trans_lt hv.1
  have hb : 0 < ballRadius d ρ := ballRadius_pos hρ
  have hB := mul_pos hb (Real.rpow_pos_of_pos hv' (1 / (d : ℝ)))
  rw [profile_shell_scaled hd hθ hκ hB φ, mul_pow, ← Real.rpow_mul_natCast hv'.le,
    show 1 / (d : ℝ) * ((2 : ℕ) : ℝ) = 2 / (d : ℝ) by push_cast; ring]
  unfold f
  field_simp

/-- Joint sampling from three independent uniforms and an independent
direction. Intervals include their right endpoint as in the counting law. -/
theorem profile_time_product (hd : 2 ≤ d) {θ κ ρ s t : ℝ} (hθ : 0 < θ) (hκ : 0 < κ)
    (hρ : 0 < ρ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) (φ : Space d →ᵇ ℝ) :
    (∫ v in s..t, θ * ∫ X : Space d,
      (if ‖X‖ < ballRadius d ρ * v ^ (1 / (d : ℝ)) then
        fundamentalSolution d (θ * κ) ‖X‖ -
          fundamentalSolution d (θ * κ) (ballRadius d ρ * v ^ (1 / (d : ℝ))) else 0) * φ X) =
      ballRadius d ρ ^ 2 / (2 * (d + 2) * κ) *
        ∫ z in {z : ℝ × sphere (0 : Space d) 1 × (ℝ × ℝ) | Radial.time d z.1 ∈ Ioc s t},
          φ ((ballRadius d ρ * Radial.time d z.1 ^ (1 / (d : ℝ))) •
            Radial.radius d z.2.2 • (z.2.1 : Space d))
          ∂Radial.uniform.prod ((uniformDirection d).prod Radial.square) := by
  let _ := uniformDirection_prob hd
  let A := {w : ℝ | Radial.time d w ∈ Ioc s t}
  let Y := fun z : ℝ × sphere (0 : Space d) 1 × (ℝ × ℝ) =>
    (ballRadius d ρ * Radial.time d z.1 ^ (1 / (d : ℝ))) •
      Radial.radius d z.2.2 • (z.2.1 : Space d)
  let F := fun z => φ (Y z)
  have hY : Measurable Y := by
    unfold Y Radial.time Radial.radius
    fun_prop
  have hF : Measurable F := φ.continuous.measurable.comp hY
  have hf : Integrable F ((Radial.uniform.restrict A).prod
      ((uniformDirection d).prod Radial.square)) := by
    exact (integrable_const ‖φ‖).mono' hF.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => φ.norm_coe_le_norm _)
  have he : {z : ℝ × sphere (0 : Space d) 1 × (ℝ × ℝ) | Radial.time d z.1 ∈ Ioc s t} =
      A ×ˢ univ := by ext; simp [A]
  rw [profile_time hd hθ hκ hρ hs hst ht φ, he, ← Measure.prod_restrict, Measure.restrict_univ,
    integral_prod _ hf]
  refine congrArg (_ * ·) (integral_congr_ae ?_)
  filter_upwards [hf.prod_right_ae] with w hw using (integral_prod _ hw).symm

end SandpileIntegration
