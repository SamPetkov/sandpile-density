import ProfileShell
import RecordContinuity

/-! # Independent variables for a typical toppling

The first uniform variable determines time. The direction is uniform on the
unit sphere, and the two remaining uniform variables determine the radius.
-/

open Filter Topology MeasureTheory SandpileBall Set BoundedContinuousFunction

namespace SandpileIntegration

abbrev Draw (d : ℕ) := ℝ × Metric.sphere (0 : Space d) 1 × ℝ × ℝ

noncomputable def sampleLaw (d : ℕ) : Measure (Draw d) :=
  Radial.uniform.prod ((uniformDirection d).prod Radial.square)

noncomputable def sampleTime (d : ℕ) (z : Draw d) := Radial.time d z.1

noncomputable def samplePoint (d : ℕ) (z : Draw d) : Space d :=
  Radial.radius d z.2.2 • (z.2.1 : Space d)

noncomputable def samplePosition (d : ℕ) (b : ℝ) (z : Draw d) : Space d :=
  (b * sampleTime d z ^ (1 / (d : ℝ))) • samplePoint d z

theorem sample_prob {d : ℕ} (hd : 2 ≤ d) : IsProbabilityMeasure (sampleLaw d) := by
  let : IsProbabilityMeasure (uniformDirection d) := uniformDirection_prob hd
  unfold sampleLaw
  infer_instance

theorem sample_time_measurable (d : ℕ) : Measurable (sampleTime d) := by
  unfold sampleTime Radial.time
  fun_prop

theorem sample_position_measurable (d : ℕ) (b : ℝ) : Measurable (samplePosition d b) := by
  have hm := sample_time_measurable d
  have hr := Radial.measurable_radius d
  unfold samplePosition samplePoint
  fun_prop

theorem sample_cdf {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (sampleLaw d).real {z | sampleTime d z ≤ t} = t ^ (1 + 2 / (d : ℝ)) := by
  let : IsProbabilityMeasure (uniformDirection d) := uniformDirection_prob hd
  have h : {z | sampleTime d z ≤ t} =
      {w | Radial.time d w ≤ t} ×ˢ (univ : Set (Metric.sphere (0 : Space d) 1 × ℝ × ℝ)) := by
    ext z
    simp [sampleTime]
  rw [Measure.real, h, sampleLaw, Measure.prod_prod, measure_univ, mul_one,
    Radial.time_cdf d hd ht, ENNReal.toReal_ofReal (Real.rpow_nonneg ht.1 _)]

theorem sample_support {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) :
    ∀ᵐ z ∂sampleLaw d, sampleTime d z ∈ Ioc (0 : ℝ) 1 ∧ ‖samplePosition d b z‖ ≤ b := by
  let : IsProbabilityMeasure (uniformDirection d) := uniformDirection_prob hd
  have hu : ∀ᵐ u ∂ Radial.uniform, u ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  have hw : ∀ᵐ z ∂ Radial.square, z ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae hu).and (Measure.quasiMeasurePreserving_snd.ae hu)
  have htime : ∀ᵐ z ∂sampleLaw d, z.1 ∈ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae hu
  have hrad : ∀ᵐ z ∂sampleLaw d, z.2.2 ∈ Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae hw)
  filter_upwards [htime, hrad] with z hz hr
  have ht : sampleTime d z ∈ Ioc (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hz.1 _, Real.rpow_le_one hz.1.le hz.2 (by positivity)⟩
  have hR := Radial.radius_mem d hr
  refine ⟨ht, ?_⟩
  have hv := mem_sphere_zero_iff_norm.mp z.2.1.property
  rw [samplePosition, samplePoint, norm_smul, norm_smul, hv, mul_one,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR.1,
    abs_of_pos (mul_pos hb (Real.rpow_pos_of_pos ht.1 _)), mul_assoc]
  exact mul_le_of_le_one_right hb.le ((mul_le_of_le_one_left hR.1.le
    (Real.rpow_le_one ht.1.le ht.2 (by positivity))).trans hR.2)

theorem sample_slice {d : ℕ} (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b)
    (H : ℝ × Space d →ᵇ ℝ) :
    (∫ z, record_slice H b (sampleTime d z) (samplePosition d b z) ∂sampleLaw d) =
      ∫ z, H (sampleTime d z, samplePoint d z) ∂sampleLaw d := by
  refine integral_congr_ae ?_
  filter_upwards [sample_support hd hb] with z hz
  have hne := (mul_pos hb (Real.rpow_pos_of_pos hz.1.1 (1 / (d : ℝ)))).ne'
  rw [record_slice_apply, samplePosition, inv_smul_smul₀ hne]

end SandpileIntegration
