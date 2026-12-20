import RecordContinuity
import TimeGrid

/-!
# Approximating a joint law by a sum of time slices

A partition starts at a positive cutoff. Drop the early interval and
evaluate the continuous test at the left endpoint of each remaining
time interval. The error on the discarded interval costs at most the test
norm times the probability of early times. The estimate does not need
independence between the time and spatial coordinates.
-/

open Filter MeasureTheory BoundedContinuousFunction SandpileBall

namespace SandpileIntegration

/-- Measurability and boundedness also give integrability through the
origin, where the time-dependent spatial scaling need not be continuous. -/
theorem integrable_record_slice {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (H : ℝ × Space d →ᵇ ℝ)
    (T : Ω → ℝ) (Y : Ω → Space d) (hT : Measurable T) (hY : Measurable Y) (b : ℝ) :
    Integrable (fun z => record_slice H b (T z) (Y z)) μ := by
  have hm : Measurable (fun z => record_slice H b (T z) (Y z)) := by
    have hs : Measurable (fun z => (b * T z ^ (1 / (d : ℝ)))⁻¹) :=
      (measurable_const.mul (hT.pow_const (1 / (d : ℝ)))).inv
    exact H.continuous.measurable.comp (hT.prodMk (hs.smul hY))
  exact Integrable.of_bound hm.aestronglyMeasurable ‖H‖
    (Eventually.of_forall fun z => by rw [record_slice_apply]; exact H.norm_coe_le_norm _)

/-- The early interval and all later approximation errors are accounted
for separately. A value at an interior node belongs to the interval on
its left, so the bound is valid for laws with atoms as well. -/
theorem joint_step_error {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (H : ℝ × Space d →ᵇ ℝ)
    (T : Ω → ℝ) (Y : Ω → Space d) (hT : Measurable T) (hY : Measurable Y)
    {K : ℝ} (hT1 : ∀ᵐ z ∂μ, T z ∈ Set.Ioc (0 : ℝ) 1) (hK : ∀ᵐ z ∂μ, ‖Y z‖ ≤ K)
    {N : ℕ} {t : ℕ → ℝ} {b δ ε : ℝ}
    (h0 : t 0 = δ) (hN : t N = 1) (ht : StrictMono t) (hε : 0 ≤ ε)
    (he : ∀ i < N, ∀ τ ∈ Set.Ioc (t i) (t (i+1)), ∀ x : Space d, ‖x‖ ≤ K →
      |record_slice H b τ x - record_slice H b (t i) x| ≤ ε) :
    ‖(∫ z, record_slice H b (T z) (Y z) ∂μ) -
      (∑ i ∈ Finset.range N, ∫ z in {z | T z ∈ Set.Ioc (t i) (t (i+1))},
        record_slice H b (t i) (Y z) ∂μ)‖ ≤
      ‖H‖ * μ.real {z | T z ≤ δ} + ε := by
  let S (i : ℕ) := {z | T z ∈ Set.Ioc (t i) (t (i+1))}
  let A := {z | T z ≤ δ}
  let G (i : ℕ) := (S i).indicator (fun z => record_slice H b (t i) (Y z))
  have hs (i : ℕ) : MeasurableSet (S i) := hT measurableSet_Ioc
  have ha : MeasurableSet A := hT measurableSet_Iic
  have hg (i : ℕ) (_ : i ∈ Finset.range N) : Integrable (G i) μ :=
    (integrable_record_slice μ H (fun _ => t i) Y measurable_const hY b).indicator (hs i)
  have heq : (∑ i ∈ Finset.range N, ∫ z in S i, record_slice H b (t i) (Y z) ∂μ) =
      ∫ z, ∑ i ∈ Finset.range N, G i z ∂μ := by
    rw [integral_finsetSum _ hg]
    exact Finset.sum_congr rfl fun i _ => (integral_indicator (hs i)).symm
  have ie := integrable_record_slice μ H T Y hT hY b
  have ig := integrable_finsetSum _ hg
  have ia := (integrable_const (μ := μ) ‖H‖).indicator ha
  have ic := integrable_const (μ := μ) ε
  rw [heq, ← integral_sub ie ig]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (ie.sub ig).norm (ia.add ic) ?_).trans_eq ?_
  · filter_upwards [hT1, hK] with z htz hyz
    change ‖record_slice H b (T z) (Y z) - (∑ i ∈ Finset.range N, G i z)‖ ≤
      A.indicator (fun _ => ‖H‖) z + ε
    have hg' : (∑ i ∈ Finset.range N, G i z) =
        ∑ i ∈ Finset.range N,
          if T z ∈ Set.Ioc (t i) (t (i+1)) then record_slice H b (t i) (Y z) else 0 := by
      exact Finset.sum_congr rfl fun i _ => by simp [G, Set.indicator, S]
    rw [hg']
    rcases le_or_gt (T z) δ with hearly | hlate
    · rw [time_grid_sum_of_le N h0 ht hearly (fun i => record_slice H b (t i) (Y z)),
        sub_zero, Set.indicator_of_mem (show z ∈ A from hearly), record_slice_apply]
      exact (H.norm_coe_le_norm _).trans (le_add_of_nonneg_right hε)
    · obtain ⟨i, ⟨hi, hmem⟩, _⟩ :=
        time_grid_unique h0 hN ht (show T z ∈ Set.Ioc δ 1 from ⟨hlate, htz.2⟩)
      rw [time_grid_sum_of_mem ht hi hmem (fun j => record_slice H b (t j) (Y z)),
        Set.indicator_of_notMem (show z ∉ A from not_le.mpr hlate), zero_add, Real.norm_eq_abs]
      exact he i (Finset.mem_range.mp hi) (T z) hmem (Y z) hyz
  · dsimp only [Pi.add_apply]
    rw [integral_add ia ic, integral_indicator_const _ ha, integral_const, smul_eq_mul, mul_comm]
    simp [A, Measure.real]

end SandpileIntegration
