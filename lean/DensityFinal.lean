import DensitySharp
import DensityBounds
import BallMean
import RecordConstants
import PortClusterCorrection
import PortClusterRates

/-!
# Density and conditional degree for the supercritical model

The degree bounds and the expansion use only Bernoulli percolation.
The estimates for the grain density use the unique constants in the
record limits. The denominator in each case is the probability that
the origin lies in the infinite cluster.
-/

open Filter Topology Asymptotics SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (lowerMean upperMean asProbability)

namespace SandpileIntegration

variable {d : ℕ} {p : unitInterval}

/-- The degree estimate is independent of the sandpile limit. -/
theorem clusterHalfDegree_bounds (hd : 2 ≤ d) (hpc : criticalProbability d < p)
    (hp : (p : ℝ) < 1) :
    lowerMean d p ≤ clusterHalfDegree d p ∧
    clusterHalfDegree d p ≤ upperMean d p ∧
    upperMean d p ≤ (d : ℝ) * p + (1 - (p : ℝ)) / 2 := by
  have hc : 0 ≤ criticalProbability d := Real.sSup_nonneg fun _ ⟨hq, _⟩ => hq.1
  have hp0 := hc.trans_lt hpc
  have hθ : 0 < percolationProbability d p :=
    percolationProbability_pos (by omega) (goodCubeEstimate hd hpc)
  rw [ball_escape] at hθ
  rw [ball_half_degree, Sandpile.ClusterExpansion.meanHalfDeg_eq_shell]
  exact Sandpile.ClusterExpansion.degree_bounds hd p hp0 hp hθ

/-- Expansion through the contribution of the two-site component.
The real parameter is in the open unit interval eventually. -/
theorem clusterHalfDegree_expansion (hd : 2 ≤ d) :
    (fun p : ℝ => clusterHalfDegree d (asProbability p) -
      ((d : ℝ) * p + (d : ℝ) * p * (1 - p) ^ (2*d) +
        (d : ℝ) * p ^ 2 * (2 * (d : ℝ) - 1 - (1 - p)) * (1 - p) ^ (4*d-2)))
      =O[𝓝[<] (1 : ℝ)] (fun p : ℝ => (1 - p) ^ (6*d-4)) := by
  simp only [ball_half_degree, Sandpile.ClusterExpansion.meanHalfDeg_eq_shell]
  exact Sandpile.ClusterExpansion.shell_half_degree_expansion hd

/-- As the bonds open, the normalized square and leaf contributions
both tend to four. For the two ladder gains the limits are eight and
four, in units of C divided by the probability of a closed bond. -/
theorem cluster_attachment_limits (hd : 2 ≤ d) :
    Tendsto (fun p : ℝ => Shell.bareIntensity d (asProbability p) /
      percolationProbability d (asProbability p) / A d p) (𝓝[<] 1) (𝓝 4) ∧
    Tendsto (fun p : ℝ => Shell.leafIntensity d (asProbability p) /
      percolationProbability d (asProbability p) / B d p) (𝓝[<] 1) (𝓝 4) ∧
    Tendsto (fun p : ℝ =>
      (2 * Shell.cornerIntensity d (asProbability p) + Shell.interiorIntensity d (asProbability p)) /
        percolationProbability d (asProbability p) / (C d p / (1 - p)))
      (𝓝[<] 1) (𝓝 8) ∧
    Tendsto (fun p : ℝ =>
      (Shell.cornerIntensity d (asProbability p) + 2 * Shell.interiorIntensity d (asProbability p)) /
        percolationProbability d (asProbability p) / (C d p / (1 - p)))
      (𝓝[<] 1) (𝓝 4) := by
  simp only [ball_escape]
  exact Shell.shape_contributions hd

/-- Strict gains for the density per cluster vertex over both elementary
bounds, including the last endpoint after eliminating the degree. -/
theorem RecordConstants.strict (hd : 2 ≤ d) (hpc : criticalProbability d < p)
    (hp : (p : ℝ) < 1) {κ ρ : ℝ} (h : RecordConstants d p κ ρ) :
    let m := clusterHalfDegree d p
    let L := ρ / percolationProbability d p
    0 < A d p ∧ 0 < B d p ∧ 0 < C d p ∧ m < L ∧ L < 2 * m - 1 ∧
    m + B d p + C d p < L ∧ L < 2 * m - 1 - A d p - C d p ∧
    2 * m - 1 - A d p - C d p < (2 * (d : ℝ) - 1) * p - A d p - C d p := by
  have hc : 0 ≤ criticalProbability d := Real.sSup_nonneg fun _ ⟨hq, _⟩ => hq.1
  have hp0 := hc.trans_lt hpc
  obtain ⟨_, hlo, hhi, _⟩ := RecordConstants.sharp hd hpc hp h
  obtain ⟨hA, hB, hC, h₁, h₂, h₃, h₄⟩ := strict_density_gains hd hp0 hp hlo hhi
  have hm := (clusterHalfDegree_bounds hd hpc hp).2.1
  have hend := strict_density_endpoint hd hp0 hp hm
  exact ⟨hA, hB, hC, h₁, h₂, h₃, h₄, by linarith only [hend]⟩

/-- The supercritical parameters alone determine a pair of constants,
and its grain component satisfies the two sharp bounds. -/
theorem density_theorem (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∃! c : ℝ × ℝ, RecordConstants d p c.1 c.2 ∧
      let m := clusterHalfDegree d p
      let L := c.2 / percolationProbability d p
      m + g d 4 p * B d p + g d 8 p * C d p ≤ lower d p m ∧
      lower d p m ≤ L ∧ L ≤ upper d p m ∧
      upper d p m ≤ 2 * m - 1 - g d 4 p * A d p -
        min 2 (1 - (p : ℝ))⁻¹ * g d 8 p * C d p ∧
      0 < A d p ∧ 0 < B d p ∧ 0 < C d p ∧ m < L ∧ L < 2 * m - 1 ∧
      m + B d p + C d p < L ∧ L < 2 * m - 1 - A d p - C d p ∧
      2 * m - 1 - A d p - C d p < (2 * (d : ℝ) - 1) * p - A d p - C d p := by
  obtain ⟨c, hc, hu⟩ := existsUnique_recordConstants d hd p hpc hp
  obtain ⟨hl, hlo, hhi, hr⟩ := RecordConstants.sharp hd hpc hp hc
  exact ⟨c, ⟨hc, hl, hlo, hhi, hr, RecordConstants.strict hd hpc hp hc⟩,
    fun _ hy => hu _ hy.1⟩

end SandpileIntegration
