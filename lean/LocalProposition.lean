import LocalBound
import LocalWeak

/-!
# The local density proposition

Weak convergence is tested against every bounded continuous function.
The subsequence in the correction term is the same one that defines the
measure. The count estimate in `ae_local_box` works independently of the
ball limit. Here the ball theorem additionally identifies the weak limit
and supplies the almost-everywhere bound on an open set.
-/

open Filter Topology MeasureTheory SandpileBall Sandpile.Density BoundedContinuousFunction

namespace SandpileIntegration

variable {d : ℕ}

/-- Weak convergence of the rescaled height measures along `s`. -/
def GrainWeakLimit (ω : Config d) (o : Site d) (u : ℕ → Site d → ℕ)
    (s : ℕ → ℕ) (μ : Measure (Space d)) : Prop :=
  ∀ φ : Space d →ᵇ ℝ,
    Tendsto (fun n => (s n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
      (heights ω o (s n) (u (s n)) x : ℝ) * φ (scaledPosition d o (s n) x))
      atTop (𝓝 (∫ x, φ x ∂μ))

/-- The box inequality holds for all closed axis-parallel boxes of positive
volume away from the pole. Only rational cubes are needed in the hypothesis
for the lower bound on an open set. -/
def LocalDensityStatement (d : ℕ) (p : unitInterval) (ρ : ℝ) : Prop :=
    ∀ᵐ ω ∂percolation d p, ∀ o ∈ infiniteCluster ω, ∀ u : ℕ → Site d → ℕ,
    (∀ᶠ n in atTop, IsOdometer ω o n (u n)) → ∀ s : ℕ → ℕ, StrictMono s →
    ∀ μ : Measure (Space d), IsFiniteMeasure μ → GrainWeakLimit ω o u s μ →
      μ = volume.withDensity (fun x => ENNReal.ofReal (grainDensity ρ x)) ∧
      (∀ x : Space d, grainDensity ρ x ≤
        percolationProbability d p * upper d p (clusterHalfDegree d p)) ∧
      (∀ (a b : Fin d → ℝ), (∀ i, a i < b i) → (0 : Space d) ∉ axisBox a b →
        percolationProbability d p * lower d p (clusterHalfDegree d p) ≤
          μ.real (axisBox a b) / volume.real (axisBox a b) +
          (d : ℝ) * liminf (fun n => untoppledRatio ω o u a b (s n)) atTop) ∧
      (∀ O : Set (Space d), IsOpen O → negligibleUntoppled ω o u s O →
        ∀ᵐ x ∂volume.restrict O,
          percolationProbability d p * lower d p (clusterHalfDegree d p) ≤ grainDensity ρ x)

theorem RecordConstants.local_proposition (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) {κ ρ : ℝ}
    (h : RecordConstants d p κ ρ) :
    LocalDensityStatement d p ρ := by
  unfold LocalDensityStatement
  filter_upwards [h.grain_coverage hd hpc hp, h.local_bound hd hpc hp] with ω hg hb
  intro o ho u hu s hs μ hfin hweak
  have he : μ = localLaw ρ := localLaw_unique h.2.1 μ fun φ =>
    tendsto_nhds_unique (hweak φ) (((hg o ho u hu).1 φ).comp hs.tendsto_atTop)
  obtain ⟨hbox, hlocal⟩ := hb o ho u hu s hs
  refine ⟨he.trans (localLaw_density ρ), (h.grain_bounds hd hpc hp).2, ?_, hlocal⟩
  intro a b hab h0
  rw [he, localLaw_real h.2.1]
  exact hbox a b hab h0

/-- The supercritical percolation model admits a common profile for every
fixed source and every subsequential weak limit. The hypothesis on the
odometer is eventual, so changing finitely many piles does not affect the result. -/
theorem ae_local_proposition (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ LocalDensityStatement d p ρ := by
  obtain ⟨_, _, _, ρ, hρ, ha⟩ := sandpile_limit_ball d hd p hpc hp
  have hR : 0 < ballRadius d ρ := ballRadius_pos hρ
  obtain ⟨a, b, hab, h0, hsub⟩ := exists_grain_box hd hR
  refine ⟨ρ, hρ, ?_⟩
  unfold LocalDensityStatement
  filter_upwards [ha, ae_local_box hd p hpc hp] with ω hball hw
  intro o ho u hu s hs μ hfin hweak
  have hlimits := hball 1 (fun _ => o) u (by
    filter_upwards [hu, fixed_source_scale hd o] with n hn hn'
    exact ⟨ho, hn', hn⟩)
  have ht := hlimits.1
  have he : μ = localLaw ρ := localLaw_unique hρ μ fun φ =>
    tendsto_nhds_unique (hweak φ) ((ht φ).comp hs.tendsto_atTop)
  -- A single interior box has the full density and eventually no loss.
  have hfull := tendsto_grain_box ho hu hR hρ ht hab
  have hinside := hsub.trans (Metric.ball_subset_ball (half_lt_self hR).le)
  have hv : 0 < volume.real (axisBox a b) := volume_real_box_pos a b hab
  rw [Set.inter_eq_self_of_subset_left hinside,
    mul_div_cancel_right₀ _ hv.ne'] at hfull
  have hz : Tendsto (untoppledRatio ω o u a b) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlimits.2.2.2.1 _ (half_pos hR) (half_lt_self hR),
      eventually_gt_atTop (0 : ℕ)] with n htop hn
    have hnone : (boxCluster ω a b o n).filter (fun x => u n x = 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx', hu0⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxV, hxJ⟩ := (mem_boxCluster hn).mp hx'
      apply (htop x hxV ?_).ne' hu0
      have hdist := hsub hxJ
      rw [Metric.mem_ball, dist_zero_right] at hdist
      linarith only [hdist]
    simp [untoppledRatio, hnone]
  obtain ⟨hl, hh⟩ := hw o ho u hu a b hab h0 id strictMono_id ρ hfull
  change _ ≤ ρ + (d : ℝ) * liminf (untoppledRatio ω o u a b) atTop at hl
  rw [hz.liminf_eq, mul_zero, add_zero] at hl
  have hbox (a' b' : Fin d → ℝ) (hwid : ∀ i, a' i < b' i)
      (hpole : (0 : Space d) ∉ axisBox a' b') :=
    (hw o ho u hu a' b' hwid hpole s hs _
      ((tendsto_grain_box ho hu hR hρ ht hwid).comp hs.tendsto_atTop)).1
  refine ⟨he.trans (localLaw_density ρ), ?_, ?_, ?_⟩
  · intro x
    apply le_trans _ hh
    unfold grainDensity
    by_cases hmem : x ∈ Metric.ball (0 : Space d) (ballRadius d ρ)
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      exact hρ.le
  · intro a' b' hwid hpole
    rw [he, localLaw_real hρ]
    exact hbox a' b' hwid hpole
  · intro O hO hzero
    apply ball_local_lower hd hρ hR hl hO
    intro z l hpos horigin hwindow
    have hwid (i : Fin d) : (z i : ℝ) < ((z i + l : ℚ) : ℝ) := by
      exact_mod_cast lt_add_of_pos_right (z i) hpos
    have h := hbox _ _ hwid horigin
    rw [hzero z l hpos horigin hwindow, mul_zero, add_zero] at h
    exact h

end SandpileIntegration
