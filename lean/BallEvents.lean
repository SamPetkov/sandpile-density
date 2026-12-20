import BallWindow
import BallTranslation
import CompleteCounts
import PortShellObserved

/-!
# Empirical frequency of complete attachments

For a fixed template S the event at a root reads the unordered configuration
translated by minus the root. The observation window checks the root itself
as well as each site whose displacement is in S. Countability of finite
templates puts all these limits on the same event.
-/

open Filter Topology MeasureTheory SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (readShell)

namespace SandpileIntegration

variable {d : ℕ}

theorem ae_ball_complete (hd : d ≠ 0) (p : unitInterval) :
    ∀ᵐ ω ∂percolation d p, ∀ S : Finset (Site d),
      ∀ a b : Fin d → ℝ, (∀ i, a i < b i) →
      ∀ (C : ℝ) (o : ℕ → Site d), (∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n) →
      Tendsto (fun n : ℕ =>
        ({x : Site d | Shell.configTranslate (-x) ((readShell d).symm ω) ∈
            Shell.inducedAttachment 0 S ∧ scaledPosition d (o n) n x ∈ axisBox a b ∧
            ∀ y ∈ S, scaledPosition d (o n) n (x+y) ∈ axisBox a b}.ncard : ℝ) /
          (n * volume.real (axisBox a b))) atTop
        (𝓝 ((Shell.iidBonds (Shell.Bond d) p).real (Shell.inducedAttachment 0 S))) := by
  refine ae_all_iff.mpr fun S => ?_
  have hA : MeasurableSet ((readShell d).symm ⁻¹' Shell.inducedAttachment 0 S) :=
    (readShell d).symm.measurable (Shell.measurable_inducedAttachment _ _)
  filter_upwards [ae_complete_box_count hd p hA] with ω hw
  intro a b hab C o ho
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [hw a b hab S C _ (half_pos hε), ho] with n hn hno
  have hh := hn (o n) hno
  rw [ball_event_real] at hh
  simp only [Set.mem_preimage, ball_shift_read] at hh
  rw [Real.dist_eq]
  exact hh.trans_lt (half_lt_self hε)

/-- The finite lattice window used in the attachment count. -/
theorem ae_ball_complete_box (hd : d ≠ 0) (p : unitInterval) :
    ∀ᵐ ω ∂percolation d p, ∀ S : Finset (Site d),
      ∀ a b : Fin d → ℝ, (∀ i, a i < b i) →
      ∀ (C : ℝ) (o : ℕ → Site d), (∀ᶠ n in atTop, ‖toEuclidean (o n)‖ ≤ C * scale d n) →
      Tendsto (fun n : ℕ =>
        ({x : Site d | Shell.configTranslate (-x) ((readShell d).symm ω) ∈
            Shell.inducedAttachment 0 S ∧ x ∈ boxSites a b (o n) n ∧
            ∀ y ∈ S, x+y ∈ boxSites a b (o n) n}.ncard : ℝ) /
          (n * volume.real (axisBox a b))) atTop
        (𝓝 ((Shell.iidBonds (Shell.Bond d) p).real (Shell.inducedAttachment 0 S))) := by
  filter_upwards [ae_ball_complete hd p] with ω hw
  intro S a b hab C o ho
  refine (hw S a b hab C o ho).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [mem_boxSites hn]

end SandpileIntegration
