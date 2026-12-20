import Tagged
import ProfileMass

/-! # Time intervals and bounded continuous functions of the firing site

All locations are in final units n^(1/d). Count an occurrence once for each
time it appears in the legal list, even if the same site fired earlier.
-/

open BoundedContinuousFunction Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

theorem ae_record_rectangles (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∃ κ : ℝ, IsHomogenizedDiffusivity d p κ ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ ω ∂(percolation d p),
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
          atTop (𝓝 (ballRadius d ρ ^ 2 / (2 * (d + 2) * κ))) ∧
        (∀ᶠ n in atTop, 0 < (recordThrough (r n) n).length) ∧
        ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ∀ φ : Space d →ᵇ ℝ,
          let θ := percolationProbability d p
          let c := ballRadius d ρ ^ 2 / (2 * (d + 2) * κ)
          let A (v : ℝ) := v ^ (1 + 2 / (d : ℝ)) * (θ *
            ∫ X, odometerProfile d (θ * κ) ρ X * φ (v ^ (1 / (d : ℝ)) • X))
          Tendsto (fun n : ℕ =>
            (∑ i ∈ Finset.range n,
              if ((i : ℝ) + 1) / n ∈ Set.Ioc s t then
                ((r n i).map fun x => φ (scaledPosition d (o n) n x)).sum
              else 0) / ((recordThrough (r n) n).length : ℝ))
            atTop (𝓝 ((A t - A s) / c)) := by
  obtain ⟨κ, hκ, ρ, hρ, ha⟩ := ae_spatial_prefix d hd p hpc hp
  have hc : 0 < ballRadius d ρ ^ 2 / (2 * (d + 2) * κ) := by
    have := ballRadius_pos (d := d) hρ
    have := hκ.1
    positivity
  refine ⟨κ, hκ, ρ, hρ, ?_⟩
  filter_upwards [ha] with ω hω
  intro C hC o r hr
  obtain ⟨hg, hm, ht⟩ := hω C hC o r hr
  have hpos : ∀ᶠ n in atTop, 0 < (recordThrough (r n) n).length := by
    filter_upwards [hm.eventually (lt_mem_nhds hc)] with n hn
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hn
  refine ⟨hg, hm, hpos, ?_⟩
  intro s t hs hst ht1 φ θ c A
  let w (n i : ℕ) := ((r n i).map fun x => φ (scaledPosition d (o n) n x)).sum
  have cut (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
      Tendsto (fun n : ℕ =>
        (∑ i ∈ Finset.range n, if ((i : ℝ) + 1) / n ≤ v then w n i else 0) /
          (n * scale d n ^ 2)) atTop (𝓝 (A v)) := by
    apply (ht v hv φ).congr'
    filter_upwards [hr, eventually_gt_atTop 0] with n hn hn0
    have hb : ⌊v * n⌋₊ ≤ n := by
      simpa only [one_mul, Nat.floor_natCast] using
        Nat.floor_mono (mul_le_mul_of_nonneg_right hv.2 (Nat.cast_nonneg n))
    rw [cutoff_sum hn0 hv, weighted_avalanche_prefix (r := r n) (ω := ω) (o := o n)
      (n := ⌊v * n⌋₊) (fun m h => hn.2.2 m (lt_of_lt_of_le h hb))
      (fun x => φ (scaledPosition d (o n) n x)) (scale d n ^ 2)]
    unfold w
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have ct := cut t ⟨hs.trans hst, ht1⟩
  have cs := cut s ⟨hs, hst.trans ht1⟩
  apply ((ct.sub cs).div hm hc.ne').congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hR : (n : ℝ) * scale d n ^ 2 ≠ 0 := (mul_pos (Nat.cast_pos.mpr hn)
    (sq_pos_of_pos (scale_pos d hn))).ne'
  rw [Pi.div_apply, ← sub_div, div_div_div_cancel_right₀ hR, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : ((i : ℝ) + 1) / n ≤ s
  · simp [Set.mem_Ioc, h, h.trans hst, not_lt.mpr h]
  · simp [Set.mem_Ioc, h, lt_of_not_ge h, w]

end SandpileIntegration
