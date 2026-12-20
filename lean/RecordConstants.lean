import UniqueConstants
import JointLimit

/-!
# Transport along the uniquely determined pair of constants

The empirical theorems use two quantifier orders. For a fixed source the
conclusion holds for each infinite history. For a moving source the extra
conclusion concerns all admissible histories at each terminal size.
-/

open Filter Topology MeasureTheory SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

/-- Each complete history obeys the grain and count limits together
with an additional property `P`. -/
def FixedRecordEvent {d : ℕ} (ω : Config d) (κ ρ : ℝ)
    (P : Site d → (ℕ → List (Site d)) → Prop) : Prop :=
  ∀ o ∈ infiniteCluster ω, ∀ r : ℕ → List (Site d),
    (∀ m : ℕ,
      let η := finalConfig ω (pointMass o m) (recordThrough r m) + pointMass o 1
      IsLegalSequence ω η (r m) ∧ IsStable ω (finalConfig ω η (r m))) →
    (∀ φ : Space d →ᵇ ℝ,
      Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
          (heights ω o n (firingCount (recordThrough r n)) x : ℝ) * φ (scaledPosition d o n x))
        atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
    Tendsto (fun n : ℕ => ((recordThrough r n).length : ℝ) / (n : ℝ) ^ (1 + 2 / (d : ℝ)))
      atTop (𝓝 (ballRadius d ρ ^ 2 / (2 * (d + 2) * κ))) ∧
    (∀ᶠ n in atTop, 0 < (recordThrough r n).length) ∧ P o r

theorem RecordConstants.fixed {d : ℕ} {p : unitInterval} (hd : 2 ≤ d)
    (hpc : criticalProbability d < p) {κ ρ : ℝ} (h : RecordConstants d p κ ρ)
    (P : ℝ → ℝ → Site d → (ℕ → List (Site d)) → Prop)
    (hP : ∃ k : ℝ, IsHomogenizedDiffusivity d p k ∧ ∃ q : ℝ, 0 < q ∧
      ∀ᵐ ω ∂(percolation d p), FixedRecordEvent ω k q (P k q)) :
    ∀ᵐ ω ∂(percolation d p), FixedRecordEvent ω κ ρ (P κ ρ) := by
  obtain ⟨k, hk, q, hq, ha⟩ := hP
  have h' : RecordConstants d p k q := by
    refine ⟨hk, hq, ?_⟩
    filter_upwards [ha] with ω hw
    intro o ho r hr
    exact ⟨(hw o ho r hr).1, (hw o ho r hr).2.1⟩
  obtain ⟨rfl, rfl⟩ := RecordConstants.unique hd hpc h h'
  exact ha

theorem RecordConstants.moving {d : ℕ} {p : unitInterval} (hd : 2 ≤ d)
    (hpc : criticalProbability d < p) {κ ρ : ℝ} (h : RecordConstants d p κ ρ)
    (P : ℝ → Config d → Prop)
    (hP : ∃ k : ℝ, IsHomogenizedDiffusivity d p k ∧ ∃ q : ℝ, 0 < q ∧
      ∀ᵐ ω ∂(percolation d p), MovingRecordLimits ω k q ∧ P q ω) :
    ∀ᵐ ω ∂(percolation d p), MovingRecordLimits ω κ ρ ∧ P ρ ω := by
  obtain ⟨k, hk, q, hq, ha⟩ := hP
  have h' := recordConstants_of_moving hd hk hq (ha.mono fun _ hw => hw.1)
  obtain ⟨rfl, rfl⟩ := RecordConstants.unique hd hpc h h'
  exact ha

/-- The supercritical model determines one pair of constants. -/
theorem existsUnique_recordConstants (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∃! c : ℝ × ℝ, RecordConstants d p c.1 c.2 := by
  obtain ⟨κ, hκ, ρ, hρ, ha⟩ := ae_uniform_joint_limit d hd p hpc hp
  have h := recordConstants_of_moving hd hκ hρ (ha.mono fun _ hw => hw.1)
  refine ⟨(κ, ρ), h, ?_⟩
  intro c hc
  obtain ⟨hk, hq⟩ := RecordConstants.unique hd hpc hc h
  exact Prod.ext hk hq

end SandpileIntegration
