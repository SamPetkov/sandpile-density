import BallBond
import BoxDensity

/-!
# Comparing the two formulas for the mean degree

A bond at the origin has one of the two signs along a coordinate axis.
Counting by signs gives the same degree as summing over the incident
bonds. Consequently the two definitions of the conditional half-degree
agree with the same factor of two.
-/

open SandpileBall MeasureTheory

namespace SandpileIntegration

variable {d : ℕ}

/-- Counting the incident bonds by signed coordinate direction keeps each
bond exactly once. -/
theorem ball_deg_zero (ω : Config d) :
    (degree ω 0 : ℝ) = Sandpile.ClusterExpansion.degZeroR ω := by
  rw [degree, Nat.cast_sum, Sandpile.ClusterExpansion.degZeroR,
    Sandpile.ClusterExpansion.incidentBonds,
    Finset.sum_image (Sandpile.ClusterExpansion.stepBond_injective _).injOn,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [bondIndicator, Sandpile.ClusterExpansion.stepBond, ball_unitVec]

/-- Both expressions are the conditional half-degree when the percolation
probability is positive. At probability zero both ratios evaluate to zero
by the convention for division in Lean. -/
theorem ball_half_degree (d : ℕ) (p : unitInterval) :
    clusterHalfDegree d p = Sandpile.ClusterExpansion.meanHalfDeg d p := by
  rw [clusterHalfDegree, integral_indicator (measurableSet_mem_infiniteCluster 0),
    ball_inf_event, ball_percolation, ball_theta,
    Sandpile.ClusterExpansion.meanHalfDeg, Sandpile.ClusterExpansion.thetaMulMOf]
  simp_rw [ball_deg_zero]
  rw [div_mul_eq_div_div, one_div, mul_comm (2 : ℝ)⁻¹, ← div_eq_mul_inv]

end SandpileIntegration
