import Topplings
import SandpilePercolationBall.Main.Theorem

/-!
# The asymptotic number of topplings for moving sources

The good configurations and their density parameter are chosen as in
Bou-Rabee's proof of Theorem 1.1. The conclusion pairs the grain limit
with the count limit so that both refer to the same radius.
-/

open SandpileBall Filter Topology MeasureTheory BoundedContinuousFunction

namespace SandpileIntegration

/-- The integer part in the half-time cutoff causes an error at most
`1/(2n)`. This treats even and odd terminal sizes together. -/
private theorem tendsto_half_ratio :
    Tendsto (fun n : ℕ => ((n / 2 : ℕ) : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℕ),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1 / ε))]
    with n hn hlarge
  have hn' : 0 < (n : ℝ) := by positivity
  have hεn : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hlarge
  have hlo : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
  have hhi : 2 * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show 2 * (n / 2) ≤ n by omega)
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hn', div_lt_iff₀ hn']
  constructor <;> nlinarith

/-- A total count equivalent along all moving sources remains valid at
the half-time cutoff for the *same* source. Separating the two parities
avoids any restriction on how the source moves between successive piles. -/
theorem planar_late_fraction {ω : Config 2} {c : ℝ} (hc : 0 < c)
    (htotal : ∀ (C : ℝ) (o : ℕ → Site 2) (u : ℕ → Site 2 → ℕ),
      (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
        ‖toEuclidean (o n)‖ ≤ C * scale 2 n ∧ IsOdometer ω (o n) n (u n)) →
      Tendsto (fun n : ℕ => (∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ)) /
        (n * scale 2 n ^ 2)) atTop (𝓝 c))
    (C : ℝ) (hC : 0 < C) (o : ℕ → Site 2) (u v : ℕ → Site 2 → ℕ)
    (hseq : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
      ‖toEuclidean (o n)‖ ≤ C * scale 2 n ∧ IsOdometer ω (o n) n (u n) ∧
      IsOdometer ω (o n) (n / 2) (v n)) :
    (∀ᶠ n in atTop, 0 < ∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ)) ∧
    Tendsto (fun n : ℕ => ((∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ)) -
      ∑ᶠ x ∈ infiniteCluster ω, (v n x : ℝ)) /
      (∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ))) atTop (𝓝 (3 / 4)) := by
  let L (n : ℕ) := ∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ)
  let H (n : ℕ) := ∑ᶠ x ∈ infiniteCluster ω, (v n x : ℝ)
  have hscale (n : ℕ) : scale 2 n ^ 2 = n := scale_pow (by decide) n
  have hfull : Tendsto (fun n => L n / (n : ℝ) ^ 2) atTop (𝓝 c) := by
    simpa only [hscale, ← sq, L] using
      htotal C o u (hseq.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  have hpos : ∀ᶠ n in atTop, 0 < L n := by
    filter_upwards [hfull.eventually (lt_mem_nhds hc)] with n hn
    exact (div_pos_iff.mp hn).elim (fun h => h.1) (fun h => absurd h.2 (not_lt.mpr (sq_nonneg _)))
  have hpart (k : ℕ) (hk : k ≤ 1) :
      Tendsto (fun m : ℕ => H (2 * m + k) / (m : ℝ) ^ 2) atTop (𝓝 c) := by
    have hsub : Tendsto (fun m : ℕ => 2 * m + k) atTop atTop :=
      tendsto_atTop_mono (fun m => show m ≤ 2 * m + k by omega) tendsto_id
    have hs : ∀ᶠ m : ℕ in atTop, o (2 * m + k) ∈ infiniteCluster ω ∧
        ‖toEuclidean (o (2 * m + k))‖ ≤ (C * 2) * scale 2 m ∧
        IsOdometer ω (o (2 * m + k)) m (v (2 * m + k)) := by
      filter_upwards [hsub.eventually hseq, eventually_gt_atTop (0 : ℕ)] with m hm hm₀
      have hfour : ((2 * m + k : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
        exact_mod_cast (show 2 * m + k ≤ 4 * m by omega)
      have hbd : scale 2 (2 * m + k) ≤ 2 * scale 2 m := by
        nlinarith [hscale (2 * m + k), hscale m, scale_nonneg 2 m]
      refine ⟨hm.1, hm.2.1.trans ?_, ?_⟩
      · rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hbd hC.le
      · have hv : IsOdometer ω (o (2 * m + k)) ((2 * m + k) / 2) (v (2 * m + k)) :=
          hm.2.2.2
        rwa [show (2 * m + k) / 2 = m by omega] at hv
    simpa only [hscale, ← sq, H] using
      htotal (C * 2) (fun m => o (2 * m + k)) (fun m => v (2 * m + k)) hs
  have hhalf : Tendsto (fun n => H n / ((n / 2 : ℕ) : ℝ) ^ 2) atTop (𝓝 c) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((Metric.tendsto_nhds.mp (hpart 0 (by decide)) ε hε).and
        (Metric.tendsto_nhds.mp (hpart 1 (by decide)) ε hε))
    filter_upwards [eventually_ge_atTop (2 * N)] with n hn
    have he := hN (n / 2) (by omega)
    change dist (H (2 * (n / 2) + 0) / ((n / 2 : ℕ) : ℝ) ^ 2) c < ε ∧
      dist (H (2 * (n / 2) + 1) / ((n / 2 : ℕ) : ℝ) ^ 2) c < ε at he
    rcases (show 2 * (n / 2) + 0 = n ∨ 2 * (n / 2) + 1 = n by omega) with heven | hodd
    · rw [heven] at he
      exact he.1
    · rw [hodd] at he
      exact he.2
  refine ⟨hpos, ?_⟩
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((hhalf.div hfull hc.ne').mul (tendsto_half_ratio.pow 2))
  rw [div_self hc.ne', show (1 : ℝ) - 1 * (1 / 2) ^ 2 = 3 / 4 by norm_num] at ht
  refine ht.congr' ?_
  filter_upwards [hpos, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  change 1 - (H n / ((n / 2 : ℕ) : ℝ) ^ 2) / (L n / (n : ℝ) ^ 2) *
    (((n / 2 : ℕ) : ℝ) / n) ^ 2 = (L n - H n) / L n
  have hn₀ : 0 < n := by omega
  have hm₀ : 0 < n / 2 := by omega
  field_simp

/-- For almost every cluster at a fixed supercritical parameter, count
every toppling of the stabilized pile. The limit holds simultaneously
along all source sequences covered by the ball theorem. -/
theorem ae_total_topplings (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∃ κ : ℝ, IsHomogenizedDiffusivity d p κ ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ ω ∂(percolation d p),
        ∀ (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ),
          (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
            ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) →
          (∀ φ : Space d →ᵇ ℝ,
            Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
                (heights ω (o n) n (u n) x : ℝ) * φ (scaledPosition d (o n) n x))
              atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
          Tendsto (fun n : ℕ => (∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ)) /
            (n * scale d n ^ 2)) atTop
            (𝓝 (ballRadius d ρ ^ 2 / (2 * (d + 2) * κ))) := by
  obtain ⟨κ, hκ⟩ := exists_isHomogenizedDiffusivity hd hpc hp
  have hgood := goodCubeEstimate hd hpc
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) hgood
  obtain ⟨lam, hlam, hloc⟩ := local_density d hd p hpc hp κ hκ
  refine ⟨κ, hκ, percolationProbability d p * lam, mul_pos hθ hlam, ?_⟩
  filter_upwards [ae_isGoodEnvironment hd hgood (densityTail_of_goodCube hd hgood)
    (greenFunctionEstimate hd hpc hp hκ) hloc] with ω hω
  intro C o u hseq
  refine ⟨(shape_of_isGoodEnvironment hd hκ.1 hlam hθ rfl hω C o u hseq).1, ?_⟩
  rw [← integral_topplings_ball hd hκ.1 (mul_pos hθ hlam)]
  exact tendsto_total_topplings hd hκ.1 hlam hθ rfl hω C o u hseq

/-- In dimension two the last half of the additions accounts for three
quarters of the topplings in the limit. Both counts refer to the same
source, which may depend on the terminal size and on the cluster. -/
theorem ae_planar_late_fraction (p : unitInterval)
    (hpc : criticalProbability 2 < p) (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂(percolation 2 p),
      ∀ C : ℝ, 0 < C → ∀ (o : ℕ → Site 2) (u v : ℕ → Site 2 → ℕ),
      (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
        ‖toEuclidean (o n)‖ ≤ C * scale 2 n ∧ IsOdometer ω (o n) n (u n) ∧
        IsOdometer ω (o n) (n / 2) (v n)) →
      (∀ᶠ n in atTop, 0 < ∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ)) ∧
      Tendsto (fun n : ℕ => ((∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ)) -
        ∑ᶠ x ∈ infiniteCluster ω, (v n x : ℝ)) /
        (∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ))) atTop (𝓝 (3 / 4)) := by
  obtain ⟨κ, hκ, ρ, hρ, ha⟩ := ae_total_topplings 2 (by decide) p hpc hp
  have hb : 0 < ballRadius 2 ρ := ballRadius_pos hρ
  have hk : 0 < κ := hκ.1
  have hc : 0 < ballRadius 2 ρ ^ 2 / (2 * ((2 : ℕ) + 2 : ℝ) * κ) := by positivity
  filter_upwards [ha] with ω hω
  exact planar_late_fraction hc (fun C o u hs => (hω C o u hs).2)

#print axioms planar_late_fraction
#print axioms ae_total_topplings
#print axioms ae_planar_late_fraction

end SandpileIntegration
