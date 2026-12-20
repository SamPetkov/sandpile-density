import GrainLimit
import BallWindow

/-!
# Grain density in windows crossing the limiting sphere

A pair of continuous bounds on the box indicator has a small integrated
error in the ambient space. The pointwise errors are nonnegative, so
restricting the integrals to the limiting ball only decreases them.
The resulting limit counts exactly the volume of overlap.
-/

open Filter Topology MeasureTheory SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

private theorem restricted_gap {d : ℕ} {U : Set (Space d)} (hU : MeasurableSet U)
    {f g : Space d → ℝ} (hf : Integrable f volume) (hg : Integrable g volume)
    (hle : ∀ x, f x ≤ g x) :
    (∫ x in U, g x) - (∫ x in U, f x) ≤ (∫ x, g x) - (∫ x, f x) := by
  rw [← integral_sub hg.restrict hf.restrict, ← integral_sub hg hf, ← integral_indicator hU]
  refine integral_mono ((hg.sub hf).indicator hU) (hg.sub hf) ?_
  intro x
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx]
    exact sub_nonneg.mpr (hle x)

/-- Approximate a compact continuity set by continuous tests, measuring
the error on any measurable region. -/
theorem grain_cutoffs_restricted {d : ℕ} {J U : Set (Space d)}
    (hJ : IsCompact J) (hb : volume (frontier J) = 0)
    (hU : MeasurableSet U) {δ : ℝ} (hδ : 0 < δ) :
    ∃ f g : Space d →ᵇ ℝ,
      (∀ x, f x ≤ J.indicator (fun _ => (1 : ℝ)) x) ∧
      (∀ x, J.indicator (fun _ => (1 : ℝ)) x ≤ g x) ∧
      volume.real (J ∩ U) - δ ≤ (∫ x in U, f x) ∧
      (∫ x in U, g x) ≤ volume.real (J ∩ U) + δ := by
  obtain ⟨f, g, hf, hfs, hg, hgs, hlo, hhi, hfi, hgi⟩ := box_cutoffs hJ hb hδ
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (hfs.isCompact_range hf).isBounded
  obtain ⟨D, hD⟩ := Metric.isBounded_range_iff.mp (hgs.isCompact_range hg).isBounded
  let I := J.indicator (fun _ => (1 : ℝ))
  have hi : Integrable I volume :=
    (integrable_indicator_iff hJ.measurableSet).mpr (integrableOn_const hJ.measure_lt_top.ne)
  have he : (∫ x, I x) = volume.real J := integral_indicator_one hJ.measurableSet
  have heU : (∫ x in U, I x) = volume.real (J ∩ U) := by
    rw [← integral_indicator hU]
    have hI : U.indicator I = (J ∩ U).indicator (1 : Space d → ℝ) := by
      ext x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
        by_cases hj : x ∈ J
        · rw [Set.indicator_of_mem (show x ∈ J ∩ U from ⟨hj,hx⟩)]
          exact Set.indicator_of_mem hj _
        · rw [Set.indicator_of_notMem (show x ∉ J ∩ U from fun h => hj h.1)]
          exact Set.indicator_of_notMem hj _
      · rw [Set.indicator_of_notMem hx,
          Set.indicator_of_notMem (show x ∉ J ∩ U from fun h => hx h.2)]
    rw [hI, integral_indicator_one (hJ.measurableSet.inter hU)]
  refine ⟨mkOfBound ⟨f, hf⟩ C hC, mkOfBound ⟨g, hg⟩ D hD, hlo, hhi, ?_, ?_⟩
  · change volume.real (J ∩ U) - δ ≤ ∫ x in U, f x
    have h := restricted_gap hU (hf.integrable_of_hasCompactSupport hfs) hi hlo
    rw [he, heU] at h
    linarith only [h, hfi]
  · change (∫ x in U, g x) ≤ volume.real (J ∩ U) + δ
    have h := restricted_gap hU hi (hg.integrable_of_hasCompactSupport hgs) hhi
    rw [he, heU] at h
    linarith only [h, hgi]

/-- In a positive-volume box, the normalized grain count converges to the
bulk density times the fraction of the box inside the limiting ball. -/
theorem tendsto_grain_box {d : ℕ} {ω : Config d} {o : Site d} {u : ℕ → Site d → ℕ}
    (ho : o ∈ infiniteCluster ω) (hu : ∀ᶠ n in atTop, IsOdometer ω o n (u n))
    {ρ R : ℝ} (_hR : 0 < R) (hρ : 0 < ρ)
    (ht : ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
        (heights ω o n (u n) x : ℝ) * φ (scaledPosition d o n x))
      atTop (𝓝 (ρ * ∫ X in Metric.ball 0 R, φ X)))
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) :
    Tendsto (fun n : ℕ => (∑ x ∈ boxCluster ω a b o n, ((heights ω o n (u n) x).toNat : ℝ)) /
      (n * volume.real (axisBox a b))) atTop
      (𝓝 (ρ * volume.real (axisBox a b ∩ Metric.ball (0 : Space d) R) /
        volume.real (axisBox a b))) := by
  have hJ : IsCompact (axisBox a b) := (compact_real_box a b).1
  have hb : volume (frontier (axisBox a b)) = 0 := (compact_real_box a b).2
  have hm : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ *
      (∑ x ∈ boxCluster ω a b o n, ((heights ω o n (u n) x).toNat : ℝ))) atTop
      (𝓝 (ρ * volume.real (axisBox a b ∩ Metric.ball (0 : Space d) R))) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    let δ := ε / (ρ + 1)
    have hδ : 0 < δ := by unfold δ; positivity
    have he : δ + ρ * δ = ε := by
      unfold δ
      field_simp
      ring
    obtain ⟨f, g, hlo, hhi, hfi, hgi⟩ := grain_cutoffs_restricted hJ hb
      (U := Metric.ball 0 R) measurableSet_ball hδ
    filter_upwards [hu, eventually_gt_atTop 0, Metric.tendsto_nhds.mp (ht f) δ hδ,
      Metric.tendsto_nhds.mp (ht g) δ hδ] with n hn hnpos hf hg
    have hl := grain_test_mono ho hn hlo
    have hh := grain_test_mono ho hn hhi
    have hU : ∀ x, x ∈ boxCluster ω a b o n ↔
        x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ axisBox a b :=
      fun _ => mem_boxCluster hnpos
    rw [grain_indicator_sum hn hU] at hl hh
    rw [Real.dist_eq, abs_lt] at hf hg ⊢
    exact ⟨by linarith only [hf.1, hl, mul_le_mul_of_nonneg_left hfi hρ.le, he],
      by linarith only [hg.2, hh, mul_le_mul_of_nonneg_left hgi hρ.le, he]⟩
  have hv : 0 < volume.real (axisBox a b) := volume_real_box_pos a b hab
  have h := hm.div tendsto_const_nhds hv.ne'
  refine h.congr fun n => ?_
  simp only [Pi.div_apply, div_eq_mul_inv, mul_inv_rev]
  ring

end SandpileIntegration
