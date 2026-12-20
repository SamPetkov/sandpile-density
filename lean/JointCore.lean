import SampleRecord
import FiringStep
import JointSteps

/-! # Passing from addition intervals to the joint distribution

The mesh is common to the limiting measure and every sufficiently long firing
record. Removing the first δ fraction of additions costs at most the test
norm times the fraction of firings in that part of the list.
-/

open Filter Topology MeasureTheory SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

theorem joint_record_of_intervals {d : ℕ} (hd : 2 ≤ d) {b K : ℝ} (hb : 0 < b)
    (o : ℕ → Site d) (r : ℕ → ℕ → List (Site d))
    (hconf : ∀ᶠ n in atTop, ∀ i < n, ∀ x ∈ r n i, ‖scaledPosition d (o n) n x‖ ≤ K)
    (hcdf : ∀ v : ℝ, v ∈ Set.Icc (0 : ℝ) 1 →
      Tendsto (fun n : ℕ => ((recordThrough (r n) ⌊v * n⌋₊).length : ℝ) /
          (recordThrough (r n) n).length) atTop (𝓝 (v ^ (1 + 2 / (d : ℝ)))))
    (hint : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun n : ℕ =>
        (∑ i ∈ Finset.range n,
          if ((i : ℝ) + 1) / n ∈ Set.Ioc s t then
            ((r n i).map fun x => φ (scaledPosition d (o n) n x)).sum
          else 0) / ((recordThrough (r n) n).length : ℝ))
        atTop (𝓝 (∫ z in {z | sampleTime d z ∈ Set.Ioc s t}, φ (samplePosition d b z)
          ∂sampleLaw d)))
    (H : ℝ × Space d →ᵇ ℝ) :
    Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, ((r n i).map fun x =>
        record_slice H b (((i : ℝ) + 1) / n) (scaledPosition d (o n) n x)).sum) /
        ((recordThrough (r n) n).length : ℝ)) atTop
      (𝓝 (∫ z, H (sampleTime d z, samplePoint d z) ∂sampleLaw d)) := by
  let : IsProbabilityMeasure (sampleLaw d) := sample_prob hd
  rw [← sample_slice hd hb H]
  apply tendsto_record_approx
  intro ε hε
  let α := 1 + 2 / (d : ℝ)
  have hα : 0 < α := by unfold α; positivity
  have ha : ContinuousAt (fun v : ℝ => ‖H‖ * v ^ α + ε / 2) 0 :=
    (continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr hα.le))).add
      continuousAt_const
  have hlim : Tendsto (fun v : ℝ => ‖H‖ * v ^ α + ε / 2) (𝓝[>] 0) (𝓝 (ε / 2)) := by
    simpa [Real.zero_rpow hα.ne'] using ha.continuousWithinAt (s := Set.Ioi (0 : ℝ)) |>.tendsto
  have hpos : ∀ᶠ v : ℝ in 𝓝[>] (0:ℝ), 0 < v := self_mem_nhdsWithin
  have hlt : ∀ᶠ v : ℝ in 𝓝[>] (0:ℝ), v < 1 :=
    (show ∀ᶠ v : ℝ in 𝓝 (0:ℝ), v < 1 from gt_mem_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ1, hsmall⟩ :=
    (hpos.and (hlt.and (hlim.eventually (gt_mem_nhds (half_lt_self hε))))).exists
  have hδI : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ.le, hδ1.le⟩
  let L := max K b
  obtain ⟨N, t, h0, h1, ht, he⟩ := exists_firing_mesh H (K := L) hδ hδ1 hb (half_pos hε)
  let A (j n : ℕ) :=
    (∑ i ∈ Finset.range n,
      if ((i : ℝ) + 1) / n ∈ Set.Ioc (t j) (t (j+1)) then
        ((r n i).map fun x => record_slice H b (t j) (scaledPosition d (o n) n x)).sum
      else 0) / ((recordThrough (r n) n).length : ℝ)
  let B (j : ℕ) := ∫ z in {z | sampleTime d z ∈ Set.Ioc (t j) (t (j+1))},
      record_slice H b (t j) (samplePosition d b z) ∂sampleLaw d
  refine ⟨fun n => ∑ j ∈ Finset.range N, A j n, ∑ j ∈ Finset.range N, B j, ?_, ?_, ?_⟩
  · refine tendsto_finsetSum _ fun j hj => ?_
    have hjN : j+1 ≤ N := Finset.mem_range.mp hj
    have hj₀ : 0 ≤ t j := hδ.le.trans (h0.symm.le.trans (ht.monotone (Nat.zero_le j)))
    have hj₁ : t (j+1) ≤ 1 := (ht.monotone hjN).trans_eq h1
    exact hint _ _ hj₀ (ht.monotone (Nat.le_succ j)) hj₁ (record_slice H b (t j))
  · have hs := ((hcdf δ hδI).const_mul ‖H‖).add_const (ε / 2)
    filter_upwards [hconf, eventually_gt_atTop (0 : ℕ),
      hs.eventually (gt_mem_nhds hsmall)] with n hn hn0 hnε
    exact (firing_step_error H (o n) (r n) t hn0 hδI h0 h1 ht (half_pos hε).le
      (fun i hi x hx => (hn i hi x hx).trans (le_max_left _ _)) he).trans hnε.le
  · have hsupp := sample_support hd hb
    have hj := joint_step_error (sampleLaw d) H (sampleTime d) (samplePosition d b)
      (sample_time_measurable d) (sample_position_measurable d b)
      (hsupp.mono fun _ hz => hz.1) (hsupp.mono fun _ hz => hz.2.trans (le_max_right K b))
      h0 h1 ht (half_pos hε).le he
    rw [Real.norm_eq_abs, sample_cdf hd hδI] at hj
    exact hj.trans hsmall.le

end SandpileIntegration
