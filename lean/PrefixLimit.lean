import Additions
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Passing a moving-source limit to arbitrary positive prefix times

With `m = ⌊t * n⌋₊` and `0 < t ≤ 1`, several terminal indices may have
the same prefix size and different source sites. Taking the uniform
estimate before changing sizes handles all of them at once. The function
being tested is real-valued and need not be positive or monotone.
-/

open SandpileBall Filter Topology MeasureTheory

namespace SandpileIntegration

/-- A conclusion valid eventually along every admissible sequence
holds eventually for every admissible choice. The reference sequence
ensures that the domains are eventually nonempty. -/
theorem eventually_over_choices {α : Type*} (P Q : ℕ → α → Prop)
    (x₀ : ℕ → α) (h₀ : ∀ᶠ n in atTop, P n (x₀ n))
    (h : ∀ x : ℕ → α, (∀ᶠ n in atTop, P n (x n)) → ∀ᶠ n in atTop, Q n (x n)) :
    ∀ᶠ n in atTop, ∀ x, P n x → Q n x := by
  classical
  have pick (n : ℕ) : ∃ y, (P n (x₀ n) → P n y) ∧ (Q n y → ∀ x, P n x → Q n x) := by
    by_cases hgood : ∀ x, P n x → Q n x
    · exact ⟨x₀ n, id, fun _ => hgood⟩
    push Not at hgood
    obtain ⟨y, hy, hb⟩ := hgood
    exact ⟨y, fun _ => hy, fun hq => absurd hq hb⟩
  choose x hx using pick
  have hseq := h x (h₀.mono fun n hn => (hx n).1 hn)
  exact hseq.mono fun n hn => (hx n).2 hn

/-- The ratio of the two grain counts tends to the requested cutoff time. -/
theorem prefix_ratio {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) atTop (𝓝 t) := by
  have hp : Tendsto (fun n : ℕ => t * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ht
  have hh := (tendsto_nat_floor_div_atTop.comp hp).mul_const t
  rw [one_mul] at hh
  refine hh.congr fun n => ?_
  simp only [Function.comp_apply, div_eq_mul_inv, mul_inv_rev]
  rw [mul_assoc, mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]

/-- A bound for the terminal source at scale `n` is a bound at scale
`⌊t * n⌋₊` with an enlarged constant whenever `t > 0`. -/
private theorem smaller_scale (d : ℕ) {t : ℝ} (ht : 0 < t)
    (hr : Tendsto (fun n : ℕ => (⌊t * n⌋₊ : ℝ) / n) atTop (𝓝 t)) :
    ∀ᶠ n : ℕ in atTop,
      scale d n ≤ (2 / t) ^ (1 / (d : ℝ)) * scale d ⌊t * n⌋₊ := by
  filter_upwards [hr.eventually (lt_mem_nhds (half_lt_self ht)),
    eventually_gt_atTop (0 : ℕ)] with n h hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he : t / 2 * n < (⌊t * n⌋₊ : ℝ) := (lt_div_iff₀ hp).mp h
  have hle : (n : ℝ) ≤ 2 / t * (⌊t * n⌋₊ : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]
    nlinarith
  unfold scale
  rw [← Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)

/-- Evaluate any signed test with a moving-source odometer limit at a
fixed fraction of a legal record. The test uses prefix size and the actual
prefix odometer, while its source is the one chosen for terminal size. -/
theorem prefix_record_limit {d : ℕ} {ω : Config d} {c : ℝ}
    (F : ℕ → Site d → (Site d → ℕ) → ℝ)
    (hlim : ∀ (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ),
      (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
        ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) →
      Tendsto (fun n => F n (o n) (u n)) atTop (𝓝 c))
    (C : ℝ) (hC : 0 < C) (o : ℕ → Site d) (r : ℕ → ℕ → List (Site d))
    (hr : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n ∧
        ∀ m < n,
          let η := finalConfig ω (pointMass (o n) m) (recordThrough (r n) m) +
            pointMass (o n) 1
          IsLegalSequence ω η (r n m) ∧ IsStable ω (finalConfig ω η (r n m)))
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    Tendsto (fun n : ℕ => F ⌊t * n⌋₊ (o n) (firingCount (recordThrough (r n) ⌊t * n⌋₊)))
      atTop (𝓝 c) := by
  let X := Site d × (Site d → ℕ)
  let m (n : ℕ) := ⌊t * n⌋₊
  let D := max C (C * (2 / t) ^ (1 / (d : ℝ)))
  let P (n : ℕ) (x : X) := x.1 ∈ infiniteCluster ω ∧
    ‖toEuclidean x.1‖ ≤ D * scale d n ∧ IsOdometer ω x.1 n x.2
  let row (n j : ℕ) : X := (o n, firingCount (recordThrough (r n) j))
  have hrow : ∀ᶠ n in atTop, ∀ j ≤ n, C * scale d n ≤ D * scale d j → P j (row n j) := by
    filter_upwards [hr] with n hn
    intro j hj hD
    obtain ⟨ho, hh, hsteps⟩ := hn
    exact ⟨ho, hh.trans hD, (record_stabilization (n := j) (r := r n) (ω := ω) (o := o n)
      (fun i hi => hsteps i (lt_of_lt_of_le hi hj))).1⟩
  have hbase : ∀ᶠ n in atTop, P n (row n n) := by
    filter_upwards [hrow] with n hn
    exact hn n le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (scale_nonneg d n))
  have hm : Tendsto m atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht)
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have he := eventually_over_choices P (fun n x => dist (F n x.1 x.2) c < ε) _
    hbase (fun x hx => Metric.tendsto_nhds.mp
      (hlim D (fun n => (x n).1) (fun n => (x n).2) hx) ε hε)
  filter_upwards [hrow, hm.eventually he, smaller_scale d ht (prefix_ratio ht)]
    with n hn hclose hscale
  have hmn : m n ≤ n := by
    simpa only [one_mul, Nat.floor_natCast] using
      Nat.floor_mono (mul_le_mul_of_nonneg_right ht₁ (Nat.cast_nonneg n))
  have hbound : C * scale d n ≤ D * scale d (m n) := by
    refine (mul_le_mul_of_nonneg_left hscale hC.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (scale_nonneg d _)
  exact hclose _ (hn (m n) hmn hbound)

end SandpileIntegration
