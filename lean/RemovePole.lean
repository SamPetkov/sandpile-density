import MovingLimit

open SandpileBall Filter Topology MeasureTheory BoundedContinuousFunction

namespace SandpileIntegration

/-- A nonnegative bounded test admits approximants that lie pointwise
below the test and converge in the integral against any integrable
density. The cutoff vanishes near the origin and outside the ball of
radius `k`. It eventually equals one at every nonzero point. -/
private theorem annular_approximation {d : ℕ} (hd : 2 ≤ d) {g : Space d → ℝ}
    (hg : Integrable g) (φ : Space d →ᵇ ℝ) (hφ : ∀ x, 0 ≤ φ x) {a : ℝ}
    (ha : a < ∫ x, g x * φ x) :
    ∃ ψ : Space d →ᵇ ℝ, HasCompactSupport (⇑ψ) ∧ (0 : Space d) ∉ tsupport (⇑ψ) ∧
      (∀ x, ψ x ≤ φ x) ∧ a < ∫ x, g x * ψ x := by
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let η (k : ℕ) (x : Space d) : ℝ := max 0 (min 1 (min (k * ‖x‖ - 1) (k - ‖x‖)))
  have hb (k : ℕ) (x : Space d) : 0 ≤ η k x ∧ η k x ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let cut (k : ℕ) : Space d →ᵇ ℝ :=
    ofNormedAddCommGroup (η k) (by unfold η; fun_prop) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb k x).1]
      exact (hb k x).2)
  have hc : Tendsto (fun k : ℕ => ∫ x, g x * (cut k * φ) x) atTop
      (𝓝 (∫ x, g x * φ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * ‖φ‖)
      (fun k => hg.1.mul (cut k * φ).continuous.aestronglyMeasurable)
      (hg.norm.mul_const _) (fun k => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_mul, BoundedContinuousFunction.mul_apply, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hη : ‖cut k x‖ ≤ 1 := by
        change ‖η k x‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (hb k x).1]
        exact (hb k x).2
      exact (mul_le_of_le_one_left (norm_nonneg _) hη).trans (φ.norm_coe_le_norm x)
    · have hne : ∀ᵐ x : Space d, x ≠ 0 := by
        rw [ae_iff]
        simp
      filter_upwards [hne] with x hx
      have hnat : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hnat.eventually (eventually_ge_atTop (1 + ‖x‖)),
        (hnat.atTop_mul_const (norm_pos_iff.mpr hx)).eventually (eventually_ge_atTop 2)]
        with k hk hk'
      have hη : cut k x = 1 := by
        change η k x = 1
        unfold η
        rw [min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]
      simp [hη]
  obtain ⟨k, hk⟩ := (hc.eventually (lt_mem_nhds ha)).exists
  refine ⟨cut k * φ, ?_, ?_, fun x => ?_, hk⟩
  · apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space d) (k : ℝ))
    intro x hx
    by_contra ho
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at ho
    have hz : cut k x = 0 := by
      change η k x = 0
      apply max_eq_left
      exact min_le_of_right_le (min_le_of_right_le (sub_nonpos.mpr ho.le))
    exact hx (by simp [hz])
  · apply notMem_tsupport_iff_eventuallyEq.mpr
    have hcont : Continuous fun x : Space d => (k : ℝ) * ‖x‖ := by fun_prop
    filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds
        (show (k : ℝ) * ‖(0 : Space d)‖ < 1 by simp))] with x hx
    have hz : cut k x = 0 := by
      change η k x = 0
      apply max_eq_left
      exact min_le_of_right_le (min_le_of_left_le (sub_nonpos.mpr hx.le))
    simp [hz]
  · exact mul_le_of_le_one_left (hφ x) (hb k x).2

/-- Upgrade convergence away from the pole to convergence against every
bounded continuous test. The total masses control any loss near the pole
or at infinity. Only order preservation, addition of constants and
negation of tests are required of the approximating functionals. -/
theorem remove_pole {d : ℕ} (hd : 2 ≤ d) (F : ℕ → (Space d →ᵇ ℝ) → ℝ)
    {g : Space d → ℝ} (hg : Integrable g)
    (hpos : ∀ᶠ n in atTop, ∀ φ ψ : Space d →ᵇ ℝ, (∀ x, φ x ≤ ψ x) → F n φ ≤ F n ψ)
    (hfields : ∀ᶠ n in atTop, ∀ (c : ℝ) (φ : Space d →ᵇ ℝ),
      F n (const (Space d) c + φ) = c * F n 1 + F n φ ∧ F n (-φ) = -F n φ)
    (hmass : Tendsto (fun n => F n 1) atTop (𝓝 (∫ x, g x)))
    (hlocal : ∀ φ : Space d →ᵇ ℝ, HasCompactSupport (⇑φ) →
      (0 : Space d) ∉ tsupport (⇑φ) →
      Tendsto (fun n => F n φ) atTop (𝓝 (∫ x, g x * φ x)))
    (φ : Space d →ᵇ ℝ) :
    Tendsto (fun n => F n φ) atTop (𝓝 (∫ x, g x * φ x)) := by
  have lower (f : Space d →ᵇ ℝ) (a : ℝ) (ha : a < ∫ x, g x * f x) :
      ∀ᶠ n in atTop, a < F n f := by
    let ψ := const (Space d) ‖f‖ + f
    have hψ (x : Space d) : 0 ≤ ψ x := by
      change 0 ≤ ‖f‖ + f x
      have hh := f.norm_coe_le_norm x
      rw [Real.norm_eq_abs, abs_le] at hh
      linarith [hh.1]
    have hi : Integrable (fun x => g x * f x) :=
      hg.mul_bdd f.continuous.aestronglyMeasurable
        (Eventually.of_forall fun x => f.norm_coe_le_norm x)
    have hshift : (∫ x, g x * ψ x) = ‖f‖ * (∫ x, g x) + (∫ x, g x * f x) := by
      simp only [ψ, BoundedContinuousFunction.add_apply, const_apply, mul_add]
      rw [integral_add (hg.mul_const _) hi, integral_mul_const, mul_comm]
    obtain ⟨χ, hχc, hχo, hχle, hb⟩ :=
      annular_approximation hd hg ψ hψ (a := ‖f‖ * (∫ x, g x) + a) (by linarith)
    have hlim := (hlocal χ hχc hχo).sub (hmass.const_mul ‖f‖)
    filter_upwards [hpos, hfields, hlim.eventually (lt_mem_nhds
        (show a < (∫ x, g x * χ x) - ‖f‖ * (∫ x, g x) by linarith))]
        with n hn hn' hn''
    have hle := hn χ ψ hχle
    rw [show F n ψ = _ from (hn' ‖f‖ f).1] at hle
    linarith
  refine tendsto_order.mpr ⟨lower φ, ?_⟩
  intro b hb
  have hh : -b < (∫ x, g x * (-φ) x) := by
    simp only [BoundedContinuousFunction.neg_apply, mul_neg, integral_neg]
    exact neg_lt_neg hb
  filter_upwards [hfields, lower (-φ) (-b) hh] with n hn hl
  rw [(hn 0 φ).2] at hl
  exact neg_lt_neg_iff.mp hl

end SandpileIntegration
