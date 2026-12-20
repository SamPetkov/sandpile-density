import MovingLimit
import SandpilePercolationBall.Sandpile.Termination

/-!
# Counts through successive additions

Each history records a separate legal list after each new grain. The
length of the concatenation counts every firing, including repetitions.
-/

open SandpileBall Filter Topology MeasureTheory

namespace SandpileIntegration

/-- Concatenate the avalanche lists for the first `n` additions. The list
`r m` belongs to addition `m+1`. -/
def recordThrough {d : ℕ} (r : ℕ → List (Site d)) : ℕ → List (Site d)
  | 0 => []
  | m + 1 => recordThrough r m ++ r m

/-- A legal history remains legal after adding a nonnegative configuration. -/
theorem legal_after_add {d : ℕ} {ω : Config d} {η ξ : Site d → ℤ}
    {xs : List (Site d)} (h : IsLegalSequence ω η xs) (hξ : ∀ x, 0 ≤ ξ x) :
    IsLegalSequence ω (η + ξ) xs := by
  induction xs generalizing η with
  | nil => exact isLegalSequence_nil _
  | cons x xs ih =>
    obtain ⟨⟨hx, hxη⟩, hxs⟩ := isLegalSequence_cons.mp h
    refine isLegalSequence_cons.mpr ⟨⟨hx, hxη.trans (le_add_of_nonneg_right (hξ x))⟩, ?_⟩
    rw [show fire ω x (η + ξ) = fire ω x η + ξ by unfold fire; abel]
    exact ih hxs

/-- A record of completed avalanches is a legal stabilization with the
additions moved to the beginning. Its length is the total odometer mass. -/
theorem record_stabilization {d : ℕ} {ω : Config d} {o : Site d}
    {r : ℕ → List (Site d)} {n : ℕ}
    (hr : ∀ m < n,
      let η := finalConfig ω (pointMass o m) (recordThrough r m) + pointMass o 1
      IsLegalSequence ω η (r m) ∧ IsStable ω (finalConfig ω η (r m))) :
    IsOdometer ω o n (firingCount (recordThrough r n)) ∧
      (∑ᶠ x ∈ infiniteCluster ω, (firingCount (recordThrough r n) x : ℝ)) =
        ((recordThrough r n).length : ℝ) := by
  have hseq : IsLegalSequence ω (pointMass o n) (recordThrough r n) ∧
      IsStable ω (finalConfig ω (pointMass o n) (recordThrough r n)) := by
    induction n with
    | zero =>
      rw [recordThrough, finalConfig_nil]
      refine ⟨isLegalSequence_nil _, ?_⟩
      intro x hx
      have hdeg := one_le_degree hx
      simp only [pointMass, Nat.cast_zero, ite_self]
      omega
    | succ n ih =>
      have h₀ := (ih (fun m hm => hr m (by omega))).1
      have hm : pointMass o (n + 1) = pointMass o n + pointMass o 1 := by
        funext x
        by_cases hx : x = o <;> simp [pointMass, hx]
      have hfinal : finalConfig ω (pointMass o (n + 1)) (recordThrough r n) =
          finalConfig ω (pointMass o n) (recordThrough r n) + pointMass o 1 := by
        rw [hm]
        unfold finalConfig
        abel
      rw [recordThrough, isLegalSequence_append, finalConfig_append, hfinal]
      refine ⟨⟨?_, (hr n (by omega)).1⟩, (hr n (by omega)).2⟩
      rw [hm]
      exact legal_after_add h₀ (pointMass_nonneg o 1)
  refine ⟨⟨recordThrough r n, hseq.1, hseq.2, rfl⟩, ?_⟩
  let xs := recordThrough r n
  let f : Site d → ℝ := fun x => (firingCount xs x : ℝ)
  have he : (infiniteCluster ω).indicator f = f := by
    funext x
    by_cases hx : x ∈ infiniteCluster ω
    · exact Set.indicator_of_mem hx _
    · have hnot : x ∉ xs := fun hmem => hx (hseq.1.mem_infiniteCluster hmem)
      rw [Set.indicator_of_notMem hx]
      simp [f, firingCount_eq_zero_iff.mpr hnot]
  change (∑ᶠ x ∈ infiniteCluster ω, f x) = (xs.length : ℝ)
  rw [finsum_mem_def, he, finsum_eq_sum_of_support_subset f (s := xs.toFinset) ?_]
  · unfold f
    rw [← Nat.cast_sum, sum_firingCount_eq_length (fun _ hx => List.mem_toFinset.mpr hx)]
  intro x hx
  refine List.mem_toFinset.mpr ?_
  by_contra h
  exact hx (by simp [f, firingCount_eq_zero_iff.mpr h])

/-- For any successive-addition histories on almost every planar cluster,
three quarters of the topplings occur after the first half of the additions
in the limit. The site and legal firing order may vary with the pile size.
The denominator is eventually positive. -/
theorem ae_planar_late_records (p : unitInterval)
    (hpc : criticalProbability 2 < p) (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂(percolation 2 p),
      ∀ C : ℝ, 0 < C → ∀ (o : ℕ → Site 2) (r : ℕ → ℕ → List (Site 2)),
      (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale 2 n ∧
        ∀ m < n,
          let η := finalConfig ω (pointMass (o n) m) (recordThrough (r n) m) +
            pointMass (o n) 1
          IsLegalSequence ω η (r n m) ∧ IsStable ω (finalConfig ω η (r n m))) →
      (∀ᶠ n in atTop, 0 < (recordThrough (r n) n).length) ∧
      Tendsto (fun n : ℕ => (((recordThrough (r n) n).length : ℝ) -
        (recordThrough (r n) (n / 2)).length) / (recordThrough (r n) n).length)
        atTop (𝓝 (3 / 4)) := by
  filter_upwards [ae_planar_late_fraction p hpc hp] with ω hω
  intro C hC o r hr
  let u := fun n => firingCount (recordThrough (r n) n)
  let v := fun n => firingCount (recordThrough (r n) (n / 2))
  have hboth : ∀ᶠ n in atTop,
      (o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale 2 n ∧
        IsOdometer ω (o n) n (u n) ∧ IsOdometer ω (o n) (n / 2) (v n)) ∧
      (∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ)) = ((recordThrough (r n) n).length : ℝ) ∧
      (∑ᶠ x ∈ infiniteCluster ω, (v n x : ℝ)) =
        ((recordThrough (r n) (n / 2)).length : ℝ) := by
    filter_upwards [hr] with n hn
    obtain ⟨ho, hh, hsteps⟩ := hn
    obtain ⟨hu, hlu⟩ := record_stabilization hsteps
    obtain ⟨hv, hlv⟩ := record_stabilization (n := n / 2) (r := r n) (ω := ω) (o := o n)
      (fun m hm => hsteps m (by omega))
    exact ⟨⟨ho, hh, hu, hv⟩, hlu, hlv⟩
  obtain ⟨hpos, hlim⟩ := hω C hC o u v (hboth.mono fun _ h => h.1)
  constructor
  · filter_upwards [hpos, hboth] with n hn h
    rw [h.2.1] at hn
    exact_mod_cast hn
  · refine hlim.congr' ?_
    filter_upwards [hboth] with n h
    rw [h.2.1, h.2.2]

/-- Every legal prefix can be finished. The least action principle bounds
its length by the total mass of a fixed stabilizing odometer. -/
theorem finish_legal_prefix {d : ℕ} {ω : Config d} {o : Site d} {n : ℕ}
    {xs : List (Site d)} (hxs : IsLegalSequence ω (pointMass o n) xs) :
    ∃ ys, IsLegalSequence ω (finalConfig ω (pointMass o n) xs) ys ∧
      IsStable ω (finalConfig ω (finalConfig ω (pointMass o n) xs) ys) := by
  obtain ⟨u, hu⟩ := exists_isOdometer ω o n
  let S := hu.finite_support.toFinset
  let N := ∑ x ∈ S, u x
  have bound (zs : List (Site d)) (hzs : IsLegalSequence ω (pointMass o n) zs) :
      zs.length ≤ N := by
    have hc : firingCount zs ≤ u := hzs.firingCount_le hu.isStable
    have hS (x : Site d) (hx : x ∈ zs) : x ∈ S :=
      (Set.Finite.mem_toFinset _).mpr (ne_of_gt ((firingCount_pos_iff.mpr hx).trans_le (hc x)))
    rw [← sum_firingCount_eq_length hS]
    exact Finset.sum_le_sum fun x _ => hc x
  have finish (k : ℕ) (zs : List (Site d)) (hzs : IsLegalSequence ω (pointMass o n) zs)
      (hk : N < zs.length + k) :
      ∃ ys, IsLegalSequence ω (finalConfig ω (pointMass o n) zs) ys ∧
        IsStable ω (finalConfig ω (finalConfig ω (pointMass o n) zs) ys) := by
    induction k generalizing zs with
    | zero =>
      have := bound zs hzs
      omega
    | succ k ih =>
      by_cases hst : IsStable ω (finalConfig ω (pointMass o n) zs)
      · exact ⟨[], isLegalSequence_nil _, by rwa [finalConfig_nil]⟩
      have hex : ∃ x, CanFire ω (finalConfig ω (pointMass o n) zs) x := by
        by_contra h
        exact hst fun x hx => lt_of_not_ge (fun hge => h ⟨x, hx, hge⟩)
      obtain ⟨x, hx⟩ := hex
      obtain ⟨ys, h₁, h₂⟩ := ih (zs ++ [x]) (isLegalSequence_append_singleton.mpr ⟨hzs, hx⟩)
        (by simp only [List.length_append, List.length_singleton]; omega)
      rw [finalConfig_append, finalConfig_singleton] at h₁ h₂
      exact ⟨x :: ys, isLegalSequence_cons.mpr ⟨hx, h₁⟩, by rwa [finalConfig_cons]⟩
  exact finish (N + 1) xs hxs (by omega)

/-- A single infinite sequence of avalanches may be chosen consistently
for all terminal sizes. Each finite avalanche starts with one grain added
to the preceding stable heights. -/
theorem exists_addition_record {d : ℕ} (ω : Config d) (o : Site d) :
    ∃ r : ℕ → List (Site d), ∀ m,
      let η := finalConfig ω (pointMass o m) (recordThrough r m) + pointMass o 1
      IsLegalSequence ω η (r m) ∧ IsStable ω (finalConfig ω η (r m)) := by
  let P (η : Site d → ℤ) (ys : List (Site d)) :=
    IsLegalSequence ω η ys ∧ IsStable ω (finalConfig ω η ys)
  have pick : ∀ η, (∃ ys, P η ys) → ∃ ys, P η ys := fun _ h => h
  choose! next hnext using pick
  let state : ℕ → Site d → ℤ := Nat.rec (pointMass o 0) fun _ η =>
    finalConfig ω (η + pointMass o 1) (next (η + pointMass o 1))
  let r (m : ℕ) := next (state m + pointMass o 1)
  have hm (n : ℕ) : pointMass o (n + 1) = pointMass o n + pointMass o 1 := by
    funext x
    by_cases hx : x = o <;> simp [pointMass, hx]
  have hstate (m : ℕ) : state m = finalConfig ω (pointMass o m) (recordThrough r m) := by
    induction m with
    | zero => rw [recordThrough, finalConfig_nil]; rfl
    | succ m ih =>
      change finalConfig ω (state m + pointMass o 1) (r m) = _
      rw [recordThrough, finalConfig_append, hm m, ih]
      congr 1
      unfold finalConfig
      abel
  refine ⟨r, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨⟨xs, hxs, _, he⟩, _⟩ := record_stabilization (n := n) (r := r) (ω := ω) (o := o) ih
    have hlegal : IsLegalSequence ω (pointMass o (n + 1)) xs := by
      rw [hm]
      exact legal_after_add hxs (pointMass_nonneg o 1)
    have hfinal : finalConfig ω (pointMass o (n + 1)) xs = state n + pointMass o 1 := by
      rw [hstate, hm]
      unfold finalConfig
      rw [he]
      abel
    have hfinish := finish_legal_prefix hlegal
    rw [hfinal] at hfinish
    change P (finalConfig ω (pointMass o n) (recordThrough r n) + pointMass o 1) (r n)
    rw [← hstate]
    exact hnext _ hfinish

/-- For almost every cluster and every fixed source on it, one infinite
record realizes the limit along its own successive prefixes. -/
theorem ae_fixed_source_record (p : unitInterval)
    (hpc : criticalProbability 2 < p) (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂(percolation 2 p), ∀ o ∈ infiniteCluster ω, ∃ r : ℕ → List (Site 2),
      (∀ m, let η := finalConfig ω (pointMass o m) (recordThrough r m) + pointMass o 1
            IsLegalSequence ω η (r m) ∧ IsStable ω (finalConfig ω η (r m))) ∧
      (∀ᶠ n in atTop, 0 < (recordThrough r n).length) ∧
      Tendsto (fun n : ℕ => (((recordThrough r n).length : ℝ) -
        (recordThrough r (n / 2)).length) / (recordThrough r n).length)
        atTop (𝓝 (3 / 4)) := by
  filter_upwards [ae_planar_late_records p hpc hp] with ω hω
  intro o ho
  obtain ⟨r, hr⟩ := exists_addition_record ω o
  refine ⟨r, hr, hω 1 one_pos (fun _ => o) (fun _ => r) ?_⟩
  filter_upwards [(tendsto_scale_atTop (by decide : 2 ≠ 0)).eventually_ge_atTop
    ‖toEuclidean o‖] with n hn
  exact ⟨ho, by simpa only [one_mul] using hn, fun m _ => hr m⟩

#print axioms legal_after_add
#print axioms record_stabilization
#print axioms ae_planar_late_records
#print axioms finish_legal_prefix
#print axioms exists_addition_record
#print axioms ae_fixed_source_record

end SandpileIntegration
