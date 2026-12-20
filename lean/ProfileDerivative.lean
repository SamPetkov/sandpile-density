import ProfileMass

/-!
# Addition-time derivative of the continuum odometer

Inside the limiting ball both terms differentiated through its radius
cancel, since the total limiting grain mass in that ball is the time.
At the moving boundary the inner derivative is zero, in agreement with
the exterior derivative.
-/

open MeasureTheory SandpileBall Metric Filter Topology

namespace SandpileIntegration

variable {d : ℕ}

private theorem mass_at_time (hd : 2 ≤ d) {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t) :
    unitBallVolume d * ρ * (ballRadius d ρ * t ^ (1 / (d : ℝ))) ^ d = t := by
  rw [mul_pow, one_div, Real.rpow_inv_natCast_pow ht.le (by omega : d ≠ 0),
    ← mul_assoc, unitBallVolume_mul_mul_ballRadius_pow (by omega) hρ, one_mul]

private theorem derivative_inside (hd : 2 ≤ d) {a ρ r t : ℝ} (ha : 0 < a) (hρ : 0 < ρ)
    {B : ℝ → ℝ} {D : ℝ} (hB : HasDerivAt B D t) (hpos : 0 < B t)
    (hmass : unitBallVolume d * ρ * B t ^ d = t) :
    HasDerivAt (fun v => v * (fundamentalSolution d a r - fundamentalSolution d a (B v)) +
      ρ / (2 * d * a) * (r ^ 2 - B v ^ 2))
      (fundamentalSolution d a r - fundamentalSolution d a (B t)) t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hw := unitBallVolume_pos d
  have hc : t / (d * unitBallVolume d * a * B t ^ (d - 1)) = ρ * B t / (d * a) := by
    have he : B t ^ d = B t ^ (d - 1) * B t := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
    rw [he] at hmass
    nth_rw 1 [← hmass]
    field_simp
  have hΓ := (hasDerivAt_fundamentalSolution (a := a) hd hpos).comp t hB
  have hi := ((hasDerivAt_id' t).mul (hΓ.const_sub (fundamentalSolution d a r))).add
    (((hB.fun_pow 2).const_sub (r ^ 2)).const_mul (ρ / (2 * d * a)))
  convert hi using 1
  · rfl
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination -D * hc

/-- At every positive time and every nonzero spatial point the time
derivative is the killed Green function. This includes the moving rim. -/
theorem hasDerivAt_time_profile (hd : 2 ≤ d) {a ρ t : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (ht : 0 < t) {X : Space d} (hX : X ≠ 0) :
    HasDerivAt (fun v : ℝ => v ^ (2 / (d : ℝ)) *
      odometerProfile d a ρ ((v ^ (1 / (d : ℝ)))⁻¹ • X))
      (if ‖X‖ < ballRadius d ρ * t ^ (1 / (d : ℝ)) then
        fundamentalSolution d a ‖X‖ -
          fundamentalSolution d a (ballRadius d ρ * t ^ (1 / (d : ℝ))) else 0) t := by
  let B : ℝ → ℝ := fun v => ballRadius d ρ * v ^ (1 / (d : ℝ))
  have hB := (Real.hasDerivAt_rpow_const (x := t) (p := 1 / (d : ℝ)) (Or.inl ht.ne')).const_mul
    (ballRadius d ρ)
  have hpos : 0 < B t := mul_pos (ballRadius_pos hρ) (Real.rpow_pos_of_pos ht _)
  let F : ℝ → ℝ := fun v => v * (fundamentalSolution d a ‖X‖ - fundamentalSolution d a (B v)) +
    ρ / (2 * d * a) * (‖X‖ ^ 2 - B v ^ 2)
  let G : ℝ → ℝ := fun v => if ‖X‖ < B v then F v else 0
  have he : (fun v : ℝ => v ^ (2 / (d : ℝ)) *
      odometerProfile d a ρ ((v ^ (1 / (d : ℝ)))⁻¹ • X)) =ᶠ[𝓝 t] G := by
    filter_upwards [lt_mem_nhds ht] with v hv
    exact time_profile_eq hd hρ hv hX
  have hF : HasDerivAt F (fundamentalSolution d a ‖X‖ - fundamentalSolution d a (B t)) t :=
    derivative_inside hd ha hρ hB hpos (mass_at_time hd hρ ht)
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  change HasDerivAt G (if ‖X‖ < B t then _ else _) t
  have hcont : ContinuousAt B t := hB.continuousAt
  rcases lt_trichotomy ‖X‖ (B t) with h | h | h
  · rw [ite_eq_left h]
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually (lt_mem_nhds h)] with v hv
    exact ite_eq_left hv
  · rw [h, ite_eq_right (lt_irrefl _)]
    have hi : HasDerivAt F 0 t := by rwa [h, sub_self] at hF
    have heq : F t = 0 := by simp [F, h]
    have hz : G t = 0 := ite_eq_right (not_lt.mpr h.ge)
    let S := {v | ‖X‖ < B v}
    have h₁ : HasDerivWithinAt G 0 S t := hi.hasDerivWithinAt.congr
      (fun _ hv => ite_eq_left hv) (hz.trans heq.symm)
    have h₂ : HasDerivWithinAt G 0 Sᶜ t := (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr
      (fun _ hv => ite_eq_right hv) hz
    simpa only [Set.union_compl_self, hasDerivWithinAt_univ] using h₁.union h₂
  · rw [ite_eq_right h.not_gt]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually (gt_mem_nhds h)] with v hv
    exact ite_eq_right (not_lt.mpr (le_of_lt hv))

/-- The spatial integral of the Green function killed at radius `B`.
The odometer differs from this Green function by a truncated quadratic.
Its integral cancels exactly against the second moment term. -/
theorem integral_green_difference (hd : 2 ≤ d) {θ κ B : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) (hB : 0 < B) :
    θ * (∫ X : Space d, if ‖X‖ < B then fundamentalSolution d (θ * κ) ‖X‖ -
      fundamentalSolution d (θ * κ) B else 0) = B ^ 2 / (2 * d * κ) := by
  let ρ := (unitBallVolume d * B ^ d)⁻¹
  have hw := unitBallVolume_pos d
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hb : ballRadius d ρ = B := ballRadius_inv_unitBallVolume_mul_pow (by omega) hB
  let S := ball (0 : Space d) B
  have hS : MeasurableSet S := measurableSet_ball
  have hv : ρ * volume.real S = 1 := by
    unfold S
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume (0 : Space d) hB,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    change ρ * (B ^ d * unitBallVolume d) = 1
    rw [mul_comm (B ^ d), inv_mul_cancel₀ (by positivity)]
  have he : (fun X : Space d => if ‖X‖ < B then fundamentalSolution d (θ * κ) ‖X‖ -
        fundamentalSolution d (θ * κ) B else 0) =
      fun X => odometerProfile d (θ * κ) ρ X -
        S.indicator (fun Y => ρ / (2 * d * (θ * κ)) * (‖Y‖ ^ 2 - B ^ 2)) X := by
    funext X
    simp only [odometerProfile, hb, S, Set.indicator, mem_ball, dist_zero_right]
    split <;> simp
  have hn : IntegrableOn (fun X : Space d => ‖X‖ ^ 2) S :=
    ((continuous_norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0 : Space d) B)).mono_set ball_subset_closedBall
  have hc : IntegrableOn (fun _ : Space d => B ^ 2) S :=
    integrableOn_const measure_ball_lt_top.ne
  have hq : IntegrableOn (fun X : Space d =>
      ρ / (2 * d * (θ * κ)) * (‖X‖ ^ 2 - B ^ 2)) S :=
    ((hn.sub hc).const_mul _)
  have hcst := integral_odometerProfile hd hθ hκ hρ
  have hm := integral_topplings_ball hd hκ hρ
  rw [hb] at hcst
  rw [hb, integral_div] at hm
  rw [he, integral_sub (integrable_odometerProfile hd hρ (θ * κ))
      (hq.integrable_indicator hS), integral_indicator hS, integral_const_mul,
    integral_sub hn hc, setIntegral_const, smul_eq_mul, mul_sub, hcst, ← hm]
  have hθρ : θ * (ρ / (2 * d * (θ * κ))) = ρ / (2 * d * κ) := by field_simp
  rw [← mul_assoc θ, hθρ]
  unfold S at *
  linear_combination B ^ 2 / (2 * d * κ) * hv

/-- The density of toppling time before normalization. -/
theorem integral_deriv_time_profile (hd : 2 ≤ d) {θ κ ρ t : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ) (hρ : 0 < ρ) (ht : 0 < t) :
    θ * (∫ X : Space d, deriv (fun v : ℝ => v ^ (2 / (d : ℝ)) *
      odometerProfile d (θ * κ) ρ ((v ^ (1 / (d : ℝ)))⁻¹ • X)) t) =
      (ballRadius d ρ * t ^ (1 / (d : ℝ))) ^ 2 / (2 * d * κ) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hB := mul_pos (ballRadius_pos (d := d) hρ) (Real.rpow_pos_of_pos ht (1 / (d : ℝ)))
  rw [← integral_green_difference hd hθ hκ hB]
  refine congrArg (θ * ·) (integral_congr_ae ?_)
  filter_upwards [Measure.ae_ne volume (0 : Space d)] with X hX
  exact (hasDerivAt_time_profile hd (mul_pos hθ hκ) hρ ht hX).deriv

/-- The radial formula used to integrate over shells in Section 4.
The lower endpoint is positive, so there is no improper integral. -/
theorem green_difference_eq_integral (hd : 2 ≤ d) {a r B : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hrB : r ≤ B) :
    fundamentalSolution d a r - fundamentalSolution d a B =
      ∫ s in r..B, 1 / (d * unitBallVolume d * a * s ^ (d - 1)) := by
  have hpos : ∀ s ∈ Set.uIcc r B, 0 < s := by
    rw [Set.uIcc_of_le hrB]
    exact fun _ h => hr.trans_le h.1
  have hderiv : ∀ s ∈ Set.uIcc r B, HasDerivAt (fun x => -fundamentalSolution d a x)
      (1 / (d * unitBallVolume d * a * s ^ (d - 1))) s := by
    intro s hs
    have h := (hasDerivAt_fundamentalSolution (a := a) hd (hpos s hs)).neg
    rw [neg_div, neg_neg] at h
    exact h
  have hint : IntervalIntegrable
      (fun s : ℝ => 1 / (d * unitBallVolume d * a * s ^ (d - 1))) volume r B := by
    have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hw := unitBallVolume_pos d
    refine ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop) ?_)
    intro s hs
    have hs' := hpos s hs
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Spatial integrability of the time derivative follows from the positive
normalization constant. -/
theorem integrable_deriv_time_profile (hd : 2 ≤ d) {a ρ t : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (ht : 0 < t) :
    Integrable fun X : Space d => deriv (fun v : ℝ => v ^ (2 / (d : ℝ)) *
      odometerProfile d a ρ ((v ^ (1 / (d : ℝ)))⁻¹ • X)) t := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have he := integral_deriv_time_profile hd zero_lt_one ha hρ ht
  rw [one_mul, one_mul] at he
  have hb : 0 < ballRadius d ρ := ballRadius_pos hρ
  by_contra hn
  rw [integral_undef hn] at he
  exact (ne_of_lt (by positivity : 0 < (ballRadius d ρ * t ^ (1 / (d : ℝ))) ^ 2 /
    (2 * d * a))) he

/-- In units of the instantaneous radius, the time derivative has the
radial integral used in the shell calculation. At relative radius one
both sides vanish. -/
theorem deriv_time_profile_at_radius (hd : 2 ≤ d) {θ κ ρ t z : ℝ} (hθ : 0 < θ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (ht : 0 < t) (hz : z ∈ Set.Ioc (0 : ℝ) 1)
    {X : Space d} (hX : ‖X‖ = ballRadius d ρ * t ^ (1 / (d : ℝ)) * z) :
    θ * deriv (fun v : ℝ => v ^ (2 / (d : ℝ)) *
      odometerProfile d (θ * κ) ρ ((v ^ (1 / (d : ℝ)))⁻¹ • X)) t =
      let B := ballRadius d ρ * t ^ (1 / (d : ℝ))
      θ / (d * unitBallVolume d * (θ * κ)) * ∫ r in B * z..B, r ^ (1 - (d : ℝ)) := by
  let B := ballRadius d ρ * t ^ (1 / (d : ℝ))
  have hB : 0 < B := mul_pos (ballRadius_pos hρ) (Real.rpow_pos_of_pos ht _)
  have hr : 0 < ‖X‖ := hX.symm ▸ mul_pos hB hz.1
  have hrB : ‖X‖ ≤ B := by rw [hX]; exact mul_le_of_le_one_right hB.le hz.2
  rw [(hasDerivAt_time_profile hd (mul_pos hθ hκ) hρ ht (norm_pos_iff.mp hr)).deriv]
  have hG : (if ‖X‖ < B then fundamentalSolution d (θ * κ) ‖X‖ -
      fundamentalSolution d (θ * κ) B else 0) =
      fundamentalSolution d (θ * κ) ‖X‖ - fundamentalSolution d (θ * κ) B := by
    rcases hrB.eq_or_lt with he | h
    · simp [he]
    · exact ite_eq_left h
  dsimp only
  rw [hG, green_difference_eq_integral hd (mul_pos hθ hκ) hr hrB, ← hX,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le hrB fun s hs => ?_
  have hsp := hr.trans hs.1
  rw [show (1 : ℝ) - d = -((d - 1 : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring,
    Real.rpow_neg hsp.le, Real.rpow_natCast]
  ring

/-- Integrating the time derivative from zero recovers the full profile
away from the source. Near time zero a fixed nonzero point is outside
the ball, which removes any singularity at the lower endpoint. -/
theorem integral_deriv_time_profile_eq (hd : 2 ≤ d) {a ρ t : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (ht : 0 ≤ t) {X : Space d} (hX : X ≠ 0) :
    (∫ s in (0 : ℝ)..t, deriv (fun v : ℝ => v ^ (2 / (d : ℝ)) *
      odometerProfile d a ρ ((v ^ (1 / (d : ℝ)))⁻¹ • X)) s) =
      t ^ (2 / (d : ℝ)) * odometerProfile d a ρ ((t ^ (1 / (d : ℝ)))⁻¹ • X) := by
  let B : ℝ → ℝ := fun v => ballRadius d ρ * v ^ (1 / (d : ℝ))
  let F : ℝ → ℝ := fun v => v ^ (2 / (d : ℝ)) *
    odometerProfile d a ρ ((v ^ (1 / (d : ℝ)))⁻¹ • X)
  let G : ℝ → ℝ := fun v => fundamentalSolution d a ‖X‖ -
    fundamentalSolution d a (max ‖X‖ (B v))
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hB : Continuous B := continuous_const.mul (Real.continuous_rpow_const (by positivity))
  have hr : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hG : Continuous G := by
    apply continuous_const.sub
    refine continuous_iff_continuousAt.mpr fun v => ?_
    have hpos : 0 < max ‖X‖ (B v) := hr.trans_le (le_max_left _ _)
    exact (continuousAt_fundamentalSolution hpos.ne').comp (f := fun s => max ‖X‖ (B s))
      (continuous_const.max hB).continuousAt
  have hderiv (v : ℝ) (hv : 0 < v) : HasDerivAt F (G v) v := by
    have H := hasDerivAt_time_profile hd ha hρ hv hX
    change HasDerivAt F (if ‖X‖ < B v then _ else _) v at H
    rcases lt_or_ge ‖X‖ (B v) with h | h
    · rw [ite_eq_left h] at H
      simpa only [G, max_eq_right h.le] using H
    · rw [ite_eq_right (not_lt.mpr h)] at H
      simpa only [G, max_eq_left h, sub_self] using H
  have h0 : F 0 = 0 := by simp [F, Real.zero_rpow (by positivity : 2 / (d : ℝ) ≠ 0)]
  have hF : ContinuousOn F (Set.Icc 0 t) := by
    intro v hv
    rcases hv.1.eq_or_lt with rfl | hv'
    · have hB0 : B 0 = 0 := by
        unfold B
        rw [Real.zero_rpow (by positivity : 1 / (d : ℝ) ≠ 0), mul_zero]
      refine continuousWithinAt_const.congr_of_eventuallyEq ?_ h0
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hB.continuousAt.eventually
          (gt_mem_nhds (hB0.trans_lt hr)))] with s hs hsr
      rcases hs.1.eq_or_lt with rfl | hs'
      · exact h0
      exact (time_profile_eq hd hρ hs' hX).trans (ite_eq_right (not_lt.mpr (le_of_lt hsr)))
    · exact (hderiv v hv').continuousAt.continuousWithinAt
  change (∫ s in (0 : ℝ)..t, deriv F s) = F t
  conv_rhs => rw [← sub_zero (F t), ← h0]
  refine (intervalIntegral.integral_congr_Ioo_of_le (μ := volume) ht
    (fun s hs => (hderiv s hs.1).deriv)).trans ?_
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hF
    (fun v hv => hderiv v hv.1) (hG.intervalIntegrable _ _)

end SandpileIntegration
