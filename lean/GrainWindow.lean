import GrainBox
import GrainCoverage
import GrainLimit

/-!
# A fully toppled window of limiting grain density ρ

The endpoints are deterministic. The box excludes the source and lies
inside the half-radius ball. Consequently all its cluster sites topple
for sufficiently large piles, while the mean number of grains per unit
Euclidean volume tends to the same ρ as in the ball theorem.
-/

open Filter Topology MeasureTheory SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

private theorem grain_window_of_limits {d : ℕ} (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ)
    {a b : Fin d → ℝ} (hab : ∀ i, a i < b i) (h0 : (0 : Space d) ∉ axisBox a b)
    (hsub : axisBox a b ⊆ Metric.ball (0 : Space d) (ballRadius d ρ / 2))
    {ω : Config d} {o : Site d} {u : ℕ → Site d → ℕ}
    (ho : o ∈ infiniteCluster ω) (hu : ∀ᶠ n in atTop, IsOdometer ω o n (u n))
    (ht : ∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
        (heights ω o n (u n) x : ℝ) * φ (scaledPosition d o n x))
      atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X)))
    (hp : ∀ ε : ℝ, 0 < ε → ε < ballRadius d ρ → ∀ᶠ n in atTop, ∀ x ∈ infiniteCluster ω,
      ‖scaledPosition d o n x‖ < ballRadius d ρ - ε → 0 < u n x) :
    ∃ U : ℕ → Finset (Site d),
      (∀ n x, x ∈ U n ↔ x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ axisBox a b) ∧
      (∀ n, o ∉ U n) ∧ (∀ᶠ n in atTop, ∀ x ∈ U n, 0 < u n x) ∧
      Tendsto (fun n : ℕ => (∑ x ∈ U n, ((heights ω o n (u n) x).toNat : ℝ)) /
        (n * volume.real (axisBox a b))) atTop (𝓝 ρ) := by
  have hR : 0 < ballRadius d ρ := ballRadius_pos hρ
  obtain ⟨hc, hb⟩ := compact_real_box a b
  obtain ⟨U, hU, hoU⟩ := exists_grain_window (by omega) ω o hc h0
  refine ⟨U, hU, hoU, ?_, tendsto_grain_window ho hu hρ ht hc hb
    (hsub.trans (Metric.ball_subset_ball (half_lt_self hR).le))
    (volume_real_box_pos a b hab) hU⟩
  filter_upwards [hp _ (half_pos hR) (half_lt_self hR)] with n hn x hx
  obtain ⟨hxV, hxJ⟩ := (hU n x).mp hx
  refine hn x hxV ?_
  have hdist := hsub hxJ
  rw [Metric.mem_ball, dist_zero_right] at hdist
  linarith only [hdist]

/-- Every pair of record constants gives a single box for all fixed
sources and all sequences of odometers, on one probability-one event. -/
theorem RecordConstants.grain_window {d : ℕ} (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) {κ ρ : ℝ}
    (h : RecordConstants d p κ ρ) :
    ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧ (0 : Space d) ∉ axisBox a b ∧
      axisBox a b ⊆ Metric.ball (0 : Space d) (ballRadius d ρ / 2) ∧
      ∀ᵐ ω ∂(percolation d p), ∀ o ∈ infiniteCluster ω, ∀ u : ℕ → Site d → ℕ,
        (∀ᶠ n in atTop, IsOdometer ω o n (u n)) →
        ∃ U : ℕ → Finset (Site d),
          (∀ n x, x ∈ U n ↔ x ∈ infiniteCluster ω ∧ scaledPosition d o n x ∈ axisBox a b) ∧
          (∀ n, o ∉ U n) ∧ (∀ᶠ n in atTop, ∀ x ∈ U n, 0 < u n x) ∧
          Tendsto (fun n : ℕ => (∑ x ∈ U n, ((heights ω o n (u n) x).toNat : ℝ)) /
            (n * volume.real (axisBox a b))) atTop (𝓝 ρ) := by
  obtain ⟨a, b, hab, h0, hsub⟩ := exists_grain_box hd (ballRadius_pos (d := d) h.2.1)
  refine ⟨a, b, hab, h0, hsub, ?_⟩
  filter_upwards [RecordConstants.grain_coverage hd hpc hp h] with ω hw
  intro o ho u hu
  obtain ⟨ht, htopp⟩ := hw o ho u hu
  exact grain_window_of_limits hd h.2.1 hab h0 hsub ho hu ht htopp

/-- At the origin the pinned ball theorem alone suffices to obtain the
fully toppled window. No assumption on record limits is necessary. -/
theorem ae_grain_window (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ a b : Fin d → ℝ, (∀ i, a i < b i) ∧
      (0 : Space d) ∉ axisBox a b ∧
      axisBox a b ⊆ Metric.ball (0 : Space d) (ballRadius d ρ / 2) ∧
      ∀ᵐ ω ∂(percolation d p), (0 : Site d) ∈ infiniteCluster ω →
        ∀ u : ℕ → Site d → ℕ, (∀ n, IsOdometer ω 0 n (u n)) →
        ∃ U : ℕ → Finset (Site d),
          (∀ n x, x ∈ U n ↔ x ∈ infiniteCluster ω ∧ scaledPosition d 0 n x ∈ axisBox a b) ∧
          (∀ n, (0 : Site d) ∉ U n) ∧ (∀ᶠ n in atTop, ∀ x ∈ U n, 0 < u n x) ∧
          Tendsto (fun n : ℕ => (∑ x ∈ U n, ((heights ω 0 n (u n) x).toNat : ℝ)) /
            (n * volume.real (axisBox a b))) atTop (𝓝 ρ) := by
  obtain ⟨_, _, _, ρ, hρ, ha⟩ := sandpile_limit_ball d hd p hpc hp
  obtain ⟨a, b, hab, h0, hsub⟩ := exists_grain_box hd (ballRadius_pos (d := d) hρ)
  refine ⟨ρ, hρ, a, b, hab, h0, hsub, ?_⟩
  filter_upwards [ha] with ω hw
  intro ho u hu
  have hlim := hw 0 (fun _ => 0) u (Eventually.of_forall fun n => ⟨ho, by simp, hu n⟩)
  exact grain_window_of_limits hd hρ hab h0 hsub ho (Eventually.of_forall hu)
    hlim.1 hlim.2.2.2.1

end SandpileIntegration
