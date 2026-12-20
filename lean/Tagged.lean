import PrefixSpatial

/-! # Spatial tests of actual avalanches

A single addition can fire a site several times. Map the test onto the
entire list before summing, so that each occurrence contributes once.
-/

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

theorem weighted_firing_list {d : ℕ} (f : Site d → ℝ) (D : Finset (Site d))
    (xs : List (Site d)) (h : ∀ x ∈ xs, x ∈ D) :
    (∑ x ∈ D, (firingCount xs x : ℝ) * f x) = (xs.map f).sum := by
  induction xs with
  | nil => simp [firingCount]
  | cons y ys ih =>
    have hy : y ∈ D := h y List.mem_cons_self
    have hys : ∀ x ∈ ys, x ∈ D := fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [firingCount_cons, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib,
      ih hys, List.map_cons, List.sum_cons]
    simp [hy, add_comm]

theorem weighted_avalanche_prefix {d n : ℕ} {ω : Config d} {o : Site d}
    {r : ℕ → List (Site d)}
    (hr : ∀ m < n,
      let η := finalConfig ω (pointMass o m) (recordThrough r m) + pointMass o 1
      IsLegalSequence ω η (r m) ∧ IsStable ω (finalConfig ω η (r m)))
    (f : Site d → ℝ) (b : ℝ) :
    (∑ᶠ x ∈ infiniteCluster ω, ((firingCount (recordThrough r n) x : ℝ) / b) * f x) =
      (∑ i ∈ Finset.range n, ((r i).map f).sum) / b := by
  classical
  have hh (m : ℕ) (hm : m ≤ n) : ∀ x ∈ recordThrough r m, x ∈ infiniteCluster ω := by
    induction m with
    | zero => simp [recordThrough]
    | succ m ih =>
      intro x hx
      rw [recordThrough, List.mem_append] at hx
      exact hx.elim (ih (by omega) x) ((hr m hm).1.mem_infiniteCluster)
  have he (m : ℕ) : ((recordThrough r m).map f).sum =
      ∑ i ∈ Finset.range m, ((r i).map f).sum := by
    induction m with
    | zero => simp [recordThrough]
    | succ m ih => rw [recordThrough, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
  let xs := recordThrough r n
  let D := xs.toFinset
  have hxD : ∀ x ∈ xs, x ∈ D := fun _ h => List.mem_toFinset.mpr h
  have hD : (D : Set (Site d)) ⊆ infiniteCluster ω :=
    fun x hx => hh n le_rfl x (List.mem_toFinset.mp hx)
  rw [finsum_mem_eq_sum_of_subset _ ?_ hD, ← he n, ← weighted_firing_list f D xs hxD,
    Finset.sum_div]
  · exact Finset.sum_congr rfl fun x _ => by dsimp [xs]; ring
  · intro x hx
    by_contra h
    have h0 := firingCount_eq_zero_iff.mpr (show x ∉ xs from fun e => h (hxD x e))
    exact hx.2 (by dsimp [xs] at h0; simp [h0])

theorem cutoff_sum {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (w : ℕ → ℝ) :
    (∑ i ∈ Finset.range n, if ((i : ℝ) + 1) / n ≤ t then w i else 0) =
      ∑ i ∈ Finset.range ⌊t * n⌋₊, w i := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hn
  have hb : ⌊t * n⌋₊ ≤ n := by
    simpa only [one_mul, Nat.floor_natCast] using
      Nat.floor_mono (mul_le_mul_of_nonneg_right ht.2 hp.le)
  rw [← Finset.sum_filter]
  congr 1
  ext i
  have hiff : ((i : ℝ) + 1) / n ≤ t ↔ i < ⌊t * n⌋₊ := by
    rw [div_le_iff₀ hp, ← Nat.succ_le_iff, Nat.le_floor_iff (mul_nonneg ht.1 hp.le),
      Nat.cast_succ]
  rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, hiff]
  exact and_iff_right_of_imp fun hi => lt_of_lt_of_le hi hb

end SandpileIntegration
