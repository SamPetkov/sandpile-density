import DensitySharp
import LocalGrain
import LocalPoint
import LocalBox

/-!
# Local density and the correction on a subsequence

The ball limit identifies the common density profile. The local estimate
still uses the actual number of untoppled sites in each box, including
boxes intersecting the limiting sphere.
-/

open Filter Topology MeasureTheory SandpileBall Sandpile.Density

namespace SandpileIntegration

variable {d : ℕ}

/-- Vanishing lower limit of the untoppled contribution on each rational
cube in the open set, excluding the source at the rescaled origin. -/
def negligibleUntoppled (ω : Config d) (o : Site d) (u : ℕ → Site d → ℕ)
    (s : ℕ → ℕ) (O : Set (Space d)) : Prop :=
  ∀ (a : Fin d → ℚ) (l : ℚ), 0 < l → (0 : Space d) ∉ rationalCube a l →
    rationalCube a l ⊆ O →
    liminf (fun n => untoppledRatio ω o u (fun i => (a i : ℝ))
      (fun i => ((a i + l : ℚ) : ℝ)) (s n)) atTop = 0

/-- The density of the limit in ambient spatial units. -/
noncomputable def grainDensity (ρ : ℝ) (x : Space d) : ℝ :=
  (Metric.ball (0 : Space d) (ballRadius d ρ)).indicator (fun _ => ρ) x

theorem RecordConstants.grain_bounds (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) {κ ρ : ℝ}
    (h : RecordConstants d p κ ρ) :
    percolationProbability d p * lower d p (clusterHalfDegree d p) ≤ ρ ∧
    ∀ x : Space d, grainDensity ρ x ≤
      percolationProbability d p * upper d p (clusterHalfDegree d p) := by
  have hθ : 0 < percolationProbability d p :=
    percolationProbability_pos (by omega) (goodCubeEstimate hd hpc)
  have he := h.sharp hd hpc hp
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ hθ).mp he.2.1
  intro x
  have hx : grainDensity ρ x ≤ ρ := by
    unfold grainDensity
    by_cases hmem : x ∈ Metric.ball (0 : Space d) (ballRadius d ρ)
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      exact h.2.1.le
  exact hx.trans (((div_le_iff₀ hθ).mp he.2.2.1).trans_eq (mul_comm _ _))

theorem RecordConstants.local_bound (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) {κ ρ : ℝ}
    (h : RecordConstants d p κ ρ) :
    ∀ᵐ ω ∂percolation d p, ∀ o ∈ infiniteCluster ω, ∀ u : ℕ → Site d → ℕ,
    (∀ᶠ n in atTop, IsOdometer ω o n (u n)) → ∀ s : ℕ → ℕ, StrictMono s →
    (∀ (a b : Fin d → ℝ), (∀ i, a i < b i) → (0 : Space d) ∉ axisBox a b →
      percolationProbability d p * lower d p (clusterHalfDegree d p) ≤
        ρ * volume.real (axisBox a b ∩ Metric.ball 0 (ballRadius d ρ)) /
          volume.real (axisBox a b) +
        (d : ℝ) * liminf (fun n => untoppledRatio ω o u a b (s n)) atTop) ∧
    (∀ O : Set (Space d), IsOpen O → negligibleUntoppled ω o u s O →
      ∀ᵐ x ∂volume.restrict O,
        percolationProbability d p * lower d p (clusterHalfDegree d p) ≤ grainDensity ρ x) := by
  have hR : 0 < ballRadius d ρ := ballRadius_pos h.2.1
  filter_upwards [ae_local_box hd p hpc hp, h.grain_coverage hd hpc hp] with ω hw hg
  intro o ho u hu s hs
  have test := (hg o ho u hu).1
  have hb (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) (h0 : (0 : Space d) ∉ axisBox a b) :=
    (hw o ho u hu a b hab h0 s hs _
      ((tendsto_grain_box ho hu hR h.2.1 test hab).comp hs.tendsto_atTop)).1
  refine ⟨hb, ?_⟩
  intro O hO hz
  apply ball_local_lower hd h.2.1 hR (h.grain_bounds hd hpc hp).1 hO
  intro a l hl h0 hsub
  have hab (i : Fin d) : (a i : ℝ) < ((a i + l : ℚ) : ℝ) := by
    exact_mod_cast lt_add_of_pos_right (a i) hl
  have he := hb _ _ hab h0
  rw [hz a l hl h0 hsub, mul_zero, add_zero] at he
  exact he

end SandpileIntegration
