import Horizon
import TimeGrid
import RecordContinuity

/-!
Sample every firing uniformly, keeping multiplicity. For the first few
additions the step approximation assigns zero. All later entries are
tested at the left endpoint of their interval.
-/

open SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

private theorem sum_grid_list {α : Type*} (xs : List α) (N : ℕ) (t : ℕ → ℝ)
    (τ : ℝ) (f : ℕ → α → ℝ) :
    (xs.map fun x => ∑ j ∈ Finset.range N,
      if τ ∈ Set.Ioc (t j) (t (j+1)) then f j x else 0).sum =
      ∑ j ∈ Finset.range N, if τ ∈ Set.Ioc (t j) (t (j+1)) then
        (xs.map (f j)).sum else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : τ ∈ Set.Ioc (t j) (t (j+1)) <;> simp [hj]

/-- A fixed mesh bound suffices at all sample sizes whose records
stay in the given ball. The source and firing history may vary. -/
theorem exists_firing_mesh {d : ℕ} (H : ℝ × Space d →ᵇ ℝ) {δ b K ε : ℝ}
    (hδ : 0 < δ) (hδ1 : δ < 1) (hb : 0 < b) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ t : ℕ → ℝ, t 0 = δ ∧ t N = 1 ∧ StrictMono t ∧
      ∀ j < N, ∀ τ ∈ Set.Ioc (t j) (t (j+1)), ∀ x : Space d, ‖x‖ ≤ K →
        |record_slice H b τ x - record_slice H b (t j) x| ≤ ε := by
  obtain ⟨η, hη, hw⟩ := uniform_record_slice H (K := K) hδ hb hε
  obtain ⟨N, t, h0, h1, ht, hm⟩ := exists_time_grid hδ hδ1 hη
  refine ⟨N, t, h0, h1, ht, ?_⟩
  intro j hj τ hτ x hx
  have hlo : δ ≤ t j := h0 ▸ ht.monotone (Nat.zero_le j)
  have hhi : t (j+1) ≤ 1 := (ht.monotone hj).trans_eq h1
  have he : |t j - τ| < η := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hτ.1.le)]
    linarith [hm j hj, hτ.2]
  exact (hw τ ⟨hlo.trans hτ.1.le, hτ.2.trans hhi⟩ (t j)
    ⟨hlo, (ht (Nat.lt_succ_self j)).le.trans hhi⟩ he x hx).le

/-- Replacing the time in each late firing by the left endpoint of its
interval costs at most `ε` in the empirical mean. The omitted early
terms cost the norm of the test times their exact fraction in the record. -/
theorem firing_step_error {d n N : ℕ} (H : ℝ × Space d →ᵇ ℝ) (o : Site d)
    (r : ℕ → List (Site d)) (t : ℕ → ℝ) {δ b K ε : ℝ}
    (hn : 0 < n) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (h0 : t 0 = δ) (h1 : t N = 1)
    (ht : StrictMono t) (hε : 0 ≤ ε)
    (hconf : ∀ i < n, ∀ x ∈ r i, ‖scaledPosition d o n x‖ ≤ K)
    (hstep : ∀ j < N, ∀ τ ∈ Set.Ioc (t j) (t (j+1)), ∀ x : Space d, ‖x‖ ≤ K →
      |record_slice H b τ x - record_slice H b (t j) x| ≤ ε) :
    |(∑ i ∈ Finset.range n, ((r i).map fun x =>
        record_slice H b (((i : ℝ)+1)/n) (scaledPosition d o n x)).sum) /
          ((recordThrough r n).length : ℝ) -
      ∑ j ∈ Finset.range N, (∑ i ∈ Finset.range n,
        if ((i : ℝ)+1)/n ∈ Set.Ioc (t j) (t (j+1)) then
          ((r i).map fun x => record_slice H b (t j) (scaledPosition d o n x)).sum
        else 0) / ((recordThrough r n).length : ℝ)| ≤
      ‖H‖ * (((recordThrough r ⌊δ*n⌋₊).length : ℝ) / (recordThrough r n).length) + ε := by
  let τ (i : ℕ) := ((i : ℝ) + 1) / n
  let f (i : ℕ) (x : Site d) := record_slice H b (τ i) (scaledPosition d o n x)
  let a (j : ℕ) (x : Site d) := record_slice H b (t j) (scaledPosition d o n x)
  let g (i : ℕ) (x : Site d) :=
    ∑ j ∈ Finset.range N, if τ i ∈ Set.Ioc (t j) (t (j+1)) then a j x else 0
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnonneg : 0 ≤ δ * n := mul_nonneg hδ.1 hn'.le
  have hm : ⌊δ * n⌋₊ ≤ n := by
    simpa only [one_mul, Nat.floor_natCast] using
      Nat.floor_mono (mul_le_mul_of_nonneg_right hδ.2 hn'.le)
  have hearly : ∀ i < ⌊δ * n⌋₊, ∀ x ∈ r i, |f i x - g i x| ≤ ‖H‖ := by
    intro i hi x _
    have hi' : τ i ≤ δ := by
      apply (div_le_iff₀ hn').mpr
      rw [← Nat.cast_succ]
      exact (Nat.le_floor_iff hnonneg).mp hi
    have hg : g i x = 0 := time_grid_sum_of_le N h0 ht hi' (fun j => a j x)
    rw [hg, sub_zero, ← Real.norm_eq_abs]
    exact ((record_slice H b (τ i)).norm_coe_le_norm _).trans (norm_record_slice_le H b _)
  have hlate : ∀ i < n, ⌊δ * n⌋₊ ≤ i → ∀ x ∈ r i, |f i x - g i x| ≤ ε := by
    intro i hi hi' x hx
    have hτ : τ i ∈ Set.Ioc δ 1 := by
      constructor
      · apply (lt_div_iff₀ hn').mpr
        rw [← Nat.cast_succ]
        exact (Nat.floor_lt hnonneg).mp (Nat.lt_succ_of_le hi')
      · apply (div_le_iff₀ hn').mpr
        rw [one_mul, ← Nat.cast_succ]
        exact Nat.cast_le.mpr hi
    obtain ⟨j, ⟨hj, hv⟩, _⟩ := time_grid_unique h0 h1 ht hτ
    have hg : g i x = a j x := time_grid_sum_of_mem ht hj hv (fun k => a k x)
    rw [hg]
    exact hstep j (Finset.mem_range.mp hj) (τ i) hv _ (hconf i hi x hx)
  have hh := record_average_error_split r f g hm hε hearly hlate
  have heq : (∑ i ∈ Finset.range n, ((r i).map (g i)).sum) =
      ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range n,
        if τ i ∈ Set.Ioc (t j) (t (j+1)) then ((r i).map (a j)).sum else 0 := by
    rw [Finset.sum_comm (s := Finset.range N)]
    exact Finset.sum_congr rfl fun i _ => sum_grid_list (r i) N t (τ i) a
  rw [heq, Finset.sum_div (Finset.range N)] at hh
  exact hh

end SandpileIntegration
