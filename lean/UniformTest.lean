import RecordLaw
import SampleRecord

/-!
# Uniform convergence of joint tests

A test is fixed before the terminal size is chosen. A putative failure of
uniformity among source sites or firing orders can therefore be witnessed
by a single sequence of admissible choices. For the constant test one, the
probability normalization also forces the list to be eventually nonempty.
-/

open Filter Topology MeasureTheory SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

/-- Convert the joint limit along moving sources into an estimate uniform
in all allowed sources and legal firing records of the same size. -/
theorem uniform_joint_test_of_sequences {d : ℕ} (hd : 2 ≤ d) {ω : Config d}
    {b : ℝ} (_hb : 0 < b)
    (hseq : ∀ C : ℝ, 0 < C → ∀ (o : ℕ → Site d) (r : ℕ → ℕ → List (Site d)),
      (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n ∧
        ∀ m < n,
          let η := finalConfig ω (pointMass (o n) m) (recordThrough (r n) m) +
            pointMass (o n) 1
          IsLegalSequence ω η (r n m) ∧ IsStable ω (finalConfig ω η (r n m))) →
      ∀ H : ℝ × Space d →ᵇ ℝ,
        Tendsto (fun n : ℕ =>
          (∑ i ∈ Finset.range n, ((r n i).map fun x =>
            record_slice H b (((i : ℝ) + 1) / n) (scaledPosition d (o n) n x)).sum) /
            ((recordThrough (r n) n).length : ℝ)) atTop
          (𝓝 (∫ z, H (sampleTime d z, samplePoint d z) ∂sampleLaw d)))
    (C : ℝ) (hC : 0 < C) (H : ℝ × Space d →ᵇ ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ o ∈ infiniteCluster ω, ‖toEuclidean o‖ ≤ C * scale d n →
      ∀ r : ℕ → List (Site d),
        (∀ m < n,
          let η := finalConfig ω (pointMass o m) (recordThrough r m) + pointMass o 1
          IsLegalSequence ω η (r m) ∧ IsStable ω (finalConfig ω η (r m))) →
        0 < (recordThrough r n).length ∧
        |(∑ i ∈ Finset.range n, ((r i).map fun x =>
          record_slice H b (((i : ℝ) + 1) / n) (scaledPosition d o n x)).sum) /
          ((recordThrough r n).length : ℝ) -
          (∫ z, H (sampleTime d z, samplePoint d z) ∂sampleLaw d)| < ε := by
  by_cases hne : (infiniteCluster ω).Nonempty
  swap
  · exact Eventually.of_forall fun _ _ ho => absurd ⟨_, ho⟩ hne
  obtain ⟨o₀, ho₀⟩ := hne
  obtain ⟨r₀, hr₀⟩ := exists_addition_record ω o₀
  let X := Site d × (ℕ → List (Site d))
  let P (n : ℕ) (x : X) := x.1 ∈ infiniteCluster ω ∧
    ‖toEuclidean x.1‖ ≤ C * scale d n ∧
    ∀ m < n,
      let η := finalConfig ω (pointMass x.1 m) (recordThrough x.2 m) + pointMass x.1 1
      IsLegalSequence ω η (x.2 m) ∧ IsStable ω (finalConfig ω η (x.2 m))
  let Q (n : ℕ) (x : X) := 0 < (recordThrough x.2 n).length ∧
    |(∑ i ∈ Finset.range n, ((x.2 i).map fun y =>
      record_slice H b (((i : ℝ) + 1) / n) (scaledPosition d x.1 n y)).sum) /
      ((recordThrough x.2 n).length : ℝ) -
      (∫ z, H (sampleTime d z, samplePoint d z) ∂sampleLaw d)| < ε
  have h₀ : ∀ᶠ n in atTop, P n (o₀, r₀) := by
    have hh := (tendsto_scale_atTop (d := d) (by omega)).const_mul_atTop hC
    filter_upwards [hh.eventually_ge_atTop ‖toEuclidean o₀‖] with n hn
    exact ⟨ho₀, hn, fun m _ => hr₀ m⟩
  have hall (x : ℕ → X) (hx : ∀ᶠ n in atTop, P n (x n)) : ∀ᶠ n in atTop, Q n (x n) := by
    have hl := hseq C hC (fun n => (x n).1) (fun n => (x n).2) hx
    let : IsProbabilityMeasure (sampleLaw d) := sample_prob hd
    have hpos : 0 < ∫ z, (1 : ℝ × Space d →ᵇ ℝ) (sampleTime d z, samplePoint d z)
        ∂sampleLaw d := by simp [Measure.real]
    filter_upwards [(hl 1).eventually (lt_mem_nhds hpos),
      Metric.tendsto_nhds.mp (hl H) ε hε] with n hn ht
    rw [Real.dist_eq] at ht
    refine ⟨?_, ht⟩
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hn
  filter_upwards [eventually_over_choices P Q _ h₀ hall] with n hn
  intro o ho hb r hr
  exact hn (o, r) ⟨ho, hb, hr⟩

end SandpileIntegration
