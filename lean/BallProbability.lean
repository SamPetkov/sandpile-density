import BallShell
import BallMean
import BallWindow

/-!
# Cluster vertices in a finite lattice window

Filtering the finite lattice window by the infinite-reach event in
unordered coordinates yields exactly the upstream cluster window.
-/

open SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (readShell meanHalfDeg_eq_shell shellMeanHalfDeg)

namespace SandpileIntegration

variable {d : ℕ}

open scoped Classical in
theorem boxCluster_eq_filter (ω : Config d) (a b : Fin d → ℝ) (o : Site d) (n : ℕ) :
    boxCluster ω a b o n = (boxSites a b o n).filter
      (fun x => (readShell d).symm ω ∈ Shell.infiniteReach Shell.opens Set.univ x) := by
  ext x
  simp only [boxCluster, Finset.mem_filter, shell_ball_infinite]

theorem ball_half_degree_shell (d : ℕ) (p : unitInterval) :
    clusterHalfDegree d p = shellMeanHalfDeg d p :=
  (ball_half_degree d p).trans (meanHalfDeg_eq_shell d p)

end SandpileIntegration
