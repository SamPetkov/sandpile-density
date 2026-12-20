import FreeBox
import FreeMeasure
import FreeRiemann
import LocalBox

/-!
# Box bounds for an arbitrary weak limit

Stability and deterministic lattice sums give a first bound on the measure
of every set. This makes all box boundaries null. The complete-attachment
estimate can now be applied along the very subsequence defining the limit,
without identifying the limit or its support in advance.
-/

open Filter Topology MeasureTheory SandpileBall Sandpile.Density BoundedContinuousFunction

namespace SandpileIntegration

variable {d : ℕ}

/-- Weak convergence against bounded continuous tests. -/
def HeightSubsequence (ω : Config d) (o : Site d) (u : ℕ → Site d → ℕ)
    (s : ℕ → ℕ) (μ : Measure (Space d)) : Prop :=
  ∀ φ : Space d →ᵇ ℝ,
    Tendsto (fun n => (s n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
      (heights ω o (s n) (u (s n)) x : ℝ) * φ (scaledPosition d o (s n) x))
      atTop (𝓝 (∫ x, φ x ∂μ))

/-- The box estimate with the mass of the limiting measure itself. -/
theorem ae_subsequence_bounds (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂percolation d p, ∀ o ∈ infiniteCluster ω, ∀ u : ℕ → Site d → ℕ,
    (∀ᶠ n in atTop, IsOdometer ω o n (u n)) → ∀ s : ℕ → ℕ, StrictMono s →
    ∀ μ : Measure (Space d), IsFiniteMeasure μ → HeightSubsequence ω o u s μ →
      μ ≪ volume ∧
      ∀ a b : Fin d → ℝ, (∀ i, a i < b i) → (0 : Space d) ∉ axisBox a b →
      percolationProbability d p * lower d p (clusterHalfDegree d p) ≤
        μ.real (axisBox a b) / volume.real (axisBox a b) +
        (d : ℝ) * liminf (fun n => untoppledRatio ω o u a b (s n)) atTop ∧
      μ.real (axisBox a b) / volume.real (axisBox a b) ≤
        percolationProbability d p * upper d p (clusterHalfDegree d p) := by
  filter_upwards [ae_local_box hd p hpc hp] with ω hw
  intro o ho u hu s hs μ hfin hweak
  have hac := free_absoluteContinuity μ (free_test_domination hd ho hu hs μ hweak)
  refine ⟨hac, ?_⟩
  intro a b hab h0
  have hnull : μ (frontier (axisBox a b)) = 0 := hac (compact_real_box a b).2
  exact hw o ho u hu a b hab h0 s hs _ (free_box_average ho hu hs μ hweak a b hnull)

end SandpileIntegration
