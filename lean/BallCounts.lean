import BallEdges
import BallCapacity
import BallProbability
import BallTranslation
import PortShellCapacity

/-!
# Capacity and edge counts in unordered bond coordinates

Pass the two bulk limits to the finite sets used for the attachment
inequalities. The half-degree is conditioned on cluster membership.
-/

open Filter Topology MeasureTheory SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (readShell)

namespace SandpileIntegration

variable {d : ℕ}

theorem ae_ball_counts (hd : 2 ≤ d) (p : unitInterval) (hpc : criticalProbability d < p) :
    ∀ᵐ ω ∂percolation d p, ∀ a b : Fin d → ℝ, (∀ i, a i < b i) →
      ∀ (C : ℝ) (o : ℕ → Site d), (∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n) →
      Tendsto (fun n : ℕ =>
          ((∑ x ∈ boxCluster ω a b (o n) n,
            Shell.openCapacity ((readShell d).symm ω) x : ℕ) : ℝ) /
            (n * volume.real (axisBox a b))) atTop
        (𝓝 (Shell.escape p (0 : Site d) ∅ * (2 * clusterHalfDegree d p - 1))) ∧
      Tendsto (fun n : ℕ =>
          (Shell.openEdgesOn ((readShell d).symm ω) (boxCluster ω a b (o n) n) : ℝ) /
            (n * volume.real (axisBox a b))) atTop
        (𝓝 (Shell.escape p (0 : Site d) ∅ * clusterHalfDegree d p)) := by
  filter_upwards [ae_box_degree_edges hd p hpc] with ω hw
  intro a b hab C o ho
  obtain ⟨he, hc⟩ := hw a b hab C o ho
  rw [← ball_escape]
  constructor
  · refine hc.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact congrArg (fun t : ℝ => t / (n * volume.real (axisBox a b)))
      (boxCluster_capacity ω a b (o n) hn).symm
  · refine he.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    rw [boxCluster_edges ω a b (o n) hn]

end SandpileIntegration
