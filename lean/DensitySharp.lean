import BallBulk
import BallTotals
import GrainWindow

/-!
# Sharp bounds for the grain density

The box inside the limiting ball supplies the empirical grain density.
Use the same realization, source and box for the capacity and edge
counts. Eventually every site in the cluster window topples, so the
finite error term vanishes before taking any limit.
-/

open Filter Topology MeasureTheory SandpileBall Sandpile.Density
open Sandpile.ClusterExpansion (readShell)

namespace SandpileIntegration

/-- The density of the addition record, divided by the probability of
percolation, lies between the two refined bounds. -/
theorem RecordConstants.sharp {d : ℕ} (hd : 2 ≤ d) {p : unitInterval}
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) {κ ρ : ℝ}
    (h : RecordConstants d p κ ρ) :
    let m := clusterHalfDegree d p
    m + g d 4 p * B d p + g d 8 p * C d p ≤ lower d p m ∧
    lower d p m ≤ ρ / percolationProbability d p ∧
    ρ / percolationProbability d p ≤ upper d p m ∧
    upper d p m ≤ 2 * m - 1 - g d 4 p * A d p -
      min 2 (1 - (p : ℝ))⁻¹ * g d 8 p * C d p := by
  have hc : 0 ≤ criticalProbability d := Real.sSup_nonneg fun _ ⟨hq, _⟩ => hq.1
  have hp0 := hc.trans_lt hpc
  have hθ : 0 < percolationProbability d p :=
    percolationProbability_pos (by omega) (goodCubeEstimate hd hpc)
  obtain ⟨a, b, hab, _, _, ha⟩ := RecordConstants.grain_window hd hpc hp h
  obtain ⟨ω, ⟨o, ho⟩, hw, hbulk⟩ := ((ae_infiniteCluster_nonempty (by omega)
    (goodCubeEstimate hd hpc)).and (ha.and (ae_ball_bulk hd p hpc))).exists
  obtain ⟨r, hr⟩ := exists_addition_record ω o
  let u := fun n => firingCount (recordThrough r n)
  have hu (n : ℕ) : IsOdometer ω o n (u n) :=
    (record_stabilization (n := n) (ω := ω) (o := o) (r := r) (fun m _ => hr m)).1
  obtain ⟨U, hU, hoU, htop, hlim⟩ := hw o ho u (Eventually.of_forall hu)
  have hscale : ∀ᶠ n in atTop, ‖toEuclidean o‖ ≤ 1 * scale d n := by
    simpa only [one_mul] using
      (tendsto_scale_atTop (d := d) (by omega)).eventually_ge_atTop ‖toEuclidean o‖
  obtain ⟨hf, hk, hb⟩ := hbulk a b hab 1 (fun _ => o) hscale
  let σ := (readShell d).symm ω
  let W := boxSites a b o
  let H := fun n x => (heights ω o n (u n) x).toNat
  let v := fun n : ℕ => (n : ℝ) * volume.real (axisBox a b)
  have he : ∀ᶠ n in atTop, U n = Shell.percolatingSites σ (W n) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    dsimp only [σ, W]
    rw [percolating_box]
    ext x
    rw [hU, mem_boxCluster hn]
  have hv : ∀ᶠ n in atTop, 0 < v n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact mul_pos (Nat.cast_pos.mpr hn) (volume_real_box_pos a b hab)
  rw [ball_escape] at hθ ⊢
  refine Shell.sharp_of_complete_windows hd p hp0 hp hθ σ W (fun _ => ∅) H v
    hv ?_ hf ?_ hk hb ?_
  · filter_upwards [he, htop] with n hen ht
    rw [hen] at ht
    have how : o ∉ W n := by
      intro hom
      apply hoU n
      rw [hen]
      exact Shell.mem_percolatingSites.mpr ⟨hom, (shell_ball_infinite ω o).mpr ho⟩
    have hz : (Shell.percolatingSites σ (W n)).filter (fun x => u n x = 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxu, hx0⟩ := Finset.mem_filter.mp hx
      exact (ht x hxu).ne' hx0
    have hfin := odometer_window_bounds hd ho (hu n) (W n) how
    dsimp only at hfin
    rw [hz] at hfin
    exact hfin
  · refine hlim.congr' ?_
    filter_upwards [he] with n hen
    rw [hen, Nat.cast_sum]
  · simp

end SandpileIntegration
