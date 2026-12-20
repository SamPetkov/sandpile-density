import BallBond
import PortClusterMeans
import PortShellEdges

/-!
# Open paths in the two bond descriptions

Changing from unordered bonds to positive coordinate labels preserves
every adjacency, and hence the whole reachable set from each site.
-/

open SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (readShell readShell_adj)

namespace SandpileIntegration

variable {d : ℕ}

theorem readShell_openAdj (ω : Shell.Bond d → Bool) (x y : Site d) :
    OpenAdj (readShell d ω) x y ↔ Shell.bondAdj ω x y := by
  rw [ball_openAdj, readShell_adj]
  exact ⟨fun h => h.2, fun h => ⟨Set.mem_univ _, h⟩⟩

theorem readShell_infinite_mem (ω : Shell.Bond d → Bool) (x : Site d) :
    x ∈ infiniteCluster (readShell d ω) ↔
      ω ∈ Shell.infiniteReach Shell.opens Set.univ x := by
  change (cluster (readShell d ω) x).Infinite ↔
    {z | Relation.ReflTransGen (Shell.linked Shell.opens ω Set.univ) x z}.Infinite
  rw [ball_cluster, show Sandpile.ClusterExpansion.OpenAdj (readShell d ω) =
      Shell.linked Shell.opens ω Set.univ from
    funext fun a => funext fun b => propext (readShell_adj ω a b)]

theorem shell_ball_adj (ω : Config d) (x y : Site d) :
    Shell.bondAdj ((readShell d).symm ω) x y ↔ OpenAdj ω x y := by
  rw [← readShell_openAdj, MeasurableEquiv.apply_symm_apply]

theorem shell_ball_infinite (ω : Config d) (x : Site d) :
    (readShell d).symm ω ∈ Shell.infiniteReach Shell.opens Set.univ x ↔
      x ∈ infiniteCluster ω := by
  rw [← readShell_infinite_mem, MeasurableEquiv.apply_symm_apply]

end SandpileIntegration
