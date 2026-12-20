import Additions

/-!
# Uniqueness of the grain density and diffusivity

Take a nonnegative test supported strictly inside both limiting balls.
The two grain limits determine the same density. Once the radii agree,
the leading coefficient of the number of firings determines the
diffusivity. One environment and one completed history suffice.
-/

open Filter Topology MeasureTheory SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

/-- Two constant densities on concentric balls of positive radius,
agreeing on every bounded continuous test, agree at the centre. -/
theorem density_eq_of_ball_tests {d : ℕ} {a b ρ σ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ φ : Space d →ᵇ ℝ, ρ * (∫ x in Metric.ball 0 a, φ x) =
      σ * (∫ x in Metric.ball 0 b, φ x)) : ρ = σ := by
  let r := min a b / 2
  have hr : 0 < r := half_pos (lt_min ha hb)
  let f (x : Space d) := max 0 (r - ‖x‖)
  have hn : 0 ≤ f := fun _ => le_max_left _ _
  have hc : Continuous f := by unfold f; fun_prop
  have hz (x : Space d) (hx : r ≤ ‖x‖) : f x = 0 := max_eq_left (sub_nonpos.mpr hx)
  have hs : HasCompactSupport f := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Space d) r) ?_
    intro x hx
    by_contra hxr
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxr
    exact hx (hz x hxr.le)
  have hp : 0 < ∫ x, f x := by
    apply hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs hn (x := 0)
    simp [f, hr.ne', max_eq_right hr.le]
  let φ : Space d →ᵇ ℝ := ofNormedAddCommGroup f hc r (fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    exact max_le hr.le (sub_le_self _ (norm_nonneg _)))
  have he (s : ℝ) (hrs : r ≤ s) : (∫ x in Metric.ball 0 s, φ x) = ∫ x, f x := by
    change (∫ x in Metric.ball 0 s, f x) = ∫ x, f x
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [Metric.mem_ball, dist_zero_right, not_lt] at hx
    exact hz x (hrs.trans hx)
  have hm := (half_lt_self (lt_min ha hb)).le
  specialize h φ
  rw [he a (hm.trans (min_le_left _ _)), he b (hm.trans (min_le_right _ _))] at h
  exact mul_right_cancel₀ hp.ne' h

/-- The two empirical limits needed to recover the constants. -/
def RecordLimits {d : ℕ} (ω : Config d) (o : Site d) (r : ℕ → List (Site d))
    (κ ρ : ℝ) : Prop :=
  (∀ φ : Space d →ᵇ ℝ,
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
        (heights ω o n (firingCount (recordThrough r n)) x : ℝ) * φ (scaledPosition d o n x))
      atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
  Tendsto (fun n : ℕ => ((recordThrough r n).length : ℝ) / (n : ℝ) ^ (1 + 2 / (d : ℝ)))
    atTop (𝓝 (ballRadius d ρ ^ 2 / (2 * (d + 2) * κ)))

theorem RecordLimits.unique {d : ℕ} {ω : Config d} {o : Site d} {r : ℕ → List (Site d)}
    {κ ρ κ' ρ' : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hκ' : 0 < κ') (hρ' : 0 < ρ')
    (h : RecordLimits ω o r κ ρ) (h' : RecordLimits ω o r κ' ρ') : κ = κ' ∧ ρ = ρ' := by
  have hb : 0 < ballRadius d ρ := ballRadius_pos hρ
  have he : ρ = ρ' :=
    density_eq_of_ball_tests (d := d) hb (ballRadius_pos (d := d) hρ')
      (fun φ => tendsto_nhds_unique (h.1 φ) (h'.1 φ))
  subst ρ'
  have hm := tendsto_nhds_unique h.2 h'.2
  have hd : 0 < 2 * ((d : ℝ) + 2) := by positivity
  have hx := (div_eq_div_iff (mul_pos hd hκ).ne' (mul_pos hd hκ').ne').mp hm
  exact ⟨(mul_left_cancel₀ hd.ne' (mul_left_cancel₀ (pow_pos hb 2).ne' hx)).symm, rfl⟩

/-- The same parameters work almost surely for every completed history. -/
def RecordConstants (d : ℕ) (p : unitInterval) (κ ρ : ℝ) : Prop :=
  IsHomogenizedDiffusivity d p κ ∧ 0 < ρ ∧
  ∀ᵐ ω ∂(percolation d p), ∀ o ∈ infiniteCluster ω, ∀ r : ℕ → List (Site d),
    (∀ m : ℕ,
      let η := finalConfig ω (pointMass o m) (recordThrough r m) + pointMass o 1
      IsLegalSequence ω η (r m) ∧ IsStable ω (finalConfig ω η (r m))) →
    RecordLimits ω o r κ ρ

/-- The events for the two pairs may differ. Intersect them with
nonemptiness of the infinite cluster and choose a completed history. -/
theorem RecordConstants.unique {d : ℕ} {p : unitInterval} (hd : 2 ≤ d)
    (hpc : criticalProbability d < p) {κ ρ κ' ρ' : ℝ}
    (h : RecordConstants d p κ ρ) (h' : RecordConstants d p κ' ρ') : κ = κ' ∧ ρ = ρ' := by
  obtain ⟨ω, ⟨o, ho⟩, hw, hw'⟩ := ((ae_infiniteCluster_nonempty (by omega)
    (goodCubeEstimate hd hpc)).and (h.2.2.and h'.2.2)).exists
  obtain ⟨r, hr⟩ := exists_addition_record ω o
  exact RecordLimits.unique h.1.1 h.2.1 h'.1.1 h'.2.1 (hw o ho r hr) (hw' o ho r hr)

/-- The grain and count conclusions for sources allowed to vary with
the terminal number of additions. -/
def MovingRecordLimits {d : ℕ} (ω : Config d) (κ ρ : ℝ) : Prop :=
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
    atTop (𝓝 (ballRadius d ρ ^ 2 / (2 * (d + 2) * κ)))

/-- A constant choice of source is eventually in the admissible region.
The two normalizations for the firing count agree for every `n`. -/
theorem recordConstants_of_moving {d : ℕ} {p : unitInterval} (hd : 2 ≤ d) {κ ρ : ℝ}
    (hκ : IsHomogenizedDiffusivity d p κ) (hρ : 0 < ρ)
    (hm : ∀ᵐ ω ∂(percolation d p), MovingRecordLimits ω κ ρ) :
    RecordConstants d p κ ρ := by
  refine ⟨hκ, hρ, ?_⟩
  filter_upwards [hm] with ω hw
  intro o ho r hr
  specialize hw 1 one_pos (fun _ => o) (fun _ => r) (by
    filter_upwards [(tendsto_scale_atTop (d := d) (by omega)).eventually
      (eventually_ge_atTop ‖toEuclidean o‖)] with n hn
    exact ⟨ho, by simpa only [one_mul] using hn, fun m _ => hr m⟩)
  have hscale (n : ℕ) : (n : ℝ) * scale d n ^ 2 = (n : ℝ) ^ (1 + 2 / (d : ℝ)) := by
    rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg _) zero_le_one (by positivity),
      Real.rpow_one, show (2 : ℝ) / d = 1 / d * (↑(2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    rfl
  exact ⟨hw.1, by simpa only [hscale] using hw.2⟩

end SandpileIntegration
