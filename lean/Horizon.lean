import Additions

/-!
# Uniform confinement and errors on a toppling record

Since each firing contributes to the terminal odometer, one spatial
bound in final units covers every avalanche. If a test is approximated
with error depending on the addition time, the total error is bounded
by its average weighted by the lengths of those avalanches.
-/

open Filter Topology MeasureTheory SandpileBall

namespace SandpileIntegration

/-- Each occurrence in a completed avalanche contributes to the
terminal odometer, including a site which is stable again at the end. -/
theorem record_fired {d n i : ℕ} (r : ℕ → List (Site d))
    (hi : i < n) {x : Site d} (hx : x ∈ r i) :
    0 < firingCount (recordThrough r n) x := by
  apply firingCount_pos_iff.mpr
  induction n with
  | zero => omega
  | succ n ih =>
    rw [recordThrough, List.mem_append]
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl | h
    · exact Or.inr hx
    · exact Or.inl (ih h)

/-- The same compact ball contains every firing in all sufficiently
long records, with sites expressed in the terminal spatial units. -/
theorem ae_record_confinement (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂(percolation d p),
      ∀ C : ℝ, 0 < C → ∀ (o : ℕ → Site d) (r : ℕ → ℕ → List (Site d)),
        (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n ∧
          ∀ m < n,
            let η := finalConfig ω (pointMass (o n) m) (recordThrough (r n) m) +
              pointMass (o n) 1
            IsLegalSequence ω η (r n m) ∧ IsStable ω (finalConfig ω η (r n m))) →
        ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, ∀ i < n, ∀ x ∈ r n i,
          ‖scaledPosition d (o n) n x‖ ≤ K := by
  obtain ⟨κ, hκ⟩ := exists_isHomogenizedDiffusivity hd hpc hp
  have good := goodCubeEstimate hd hpc
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) good
  obtain ⟨lam, _, hloc⟩ := local_density d hd p hpc hp κ hκ
  filter_upwards [ae_isGoodEnvironment hd good (densityTail_of_goodCube hd good)
    (greenFunctionEstimate hd hpc hp hκ) hloc] with ω hω
  intro C _ o r hr
  let u (n : ℕ) := firingCount (recordThrough (r n) n)
  have hu : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n ∧
      IsOdometer ω (o n) n (u n) :=
    hr.mono fun _ hn => ⟨hn.1, hn.2.1, (record_stabilization hn.2.2).1⟩
  obtain ⟨K, hK⟩ := IsGoodEnvironment.confinement hd hκ.1 hθ hω hu
  refine ⟨max K 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  filter_upwards [hu, hK] with n hn hconf
  intro i hi x hx
  have hpos : 0 < u n x := record_fired (r n) hi hx
  exact (hconf x (hn.2.2.pos_of_pos hpos)).trans (le_max_left _ _)

/-- Counting all repetitions turns the sum of the sizes of the avalanches
into the length of the full record. -/
theorem record_total_length {d : ℕ} (r : ℕ → List (Site d)) (n : ℕ) :
    (∑ i ∈ Finset.range n, ((r i).length : ℝ)) = ((recordThrough r n).length : ℝ) := by
  induction n with
  | zero => simp [recordThrough]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, recordThrough, List.length_append, Nat.cast_add]

private theorem list_error {α : Type*} (xs : List α) (f g : α → ℝ) (δ : ℝ)
    (h : ∀ x ∈ xs, |f x - g x| ≤ δ) :
    |(xs.map f).sum - (xs.map g).sum| ≤ (xs.length : ℝ) * δ := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_sub_add_comm, add_comm _ δ]
    exact (abs_add_le _ _).trans (add_le_add (h y List.mem_cons_self)
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- The error can vary with addition time. An empty avalanche then
contributes nothing regardless of the error allowance at that time. -/
theorem record_average_error_by_time {d n : ℕ} (r : ℕ → List (Site d))
    (f g : ℕ → Site d → ℝ) (δ : ℕ → ℝ)
    (h : ∀ i < n, ∀ x ∈ r i, |f i x - g i x| ≤ δ i) :
    |(∑ i ∈ Finset.range n, ((r i).map (f i)).sum) / ((recordThrough r n).length : ℝ) -
      (∑ i ∈ Finset.range n, ((r i).map (g i)).sum) / ((recordThrough r n).length : ℝ)| ≤
      (∑ i ∈ Finset.range n, ((r i).length : ℝ) * δ i) / ((recordThrough r n).length : ℝ) := by
  have hnn : |((recordThrough r n).length : ℝ)| = (recordThrough r n).length :=
    abs_of_nonneg (Nat.cast_nonneg _)
  rw [← sub_div, abs_div, hnn, ← Finset.sum_sub_distrib]
  refine div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    (Nat.cast_nonneg _)
  exact Finset.sum_le_sum fun i hi => list_error (r i) (f i) (g i) (δ i)
    (h i (Finset.mem_range.mp hi))

/-- Uniform error on the actual firing lists controls the difference of
their empirical averages, with no bound needed at unvisited sites. -/
theorem record_average_error {d n : ℕ} (r : ℕ → List (Site d))
    (f g : ℕ → Site d → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ i < n, ∀ x ∈ r i, |f i x - g i x| ≤ δ) :
    |(∑ i ∈ Finset.range n, ((r i).map (f i)).sum) / ((recordThrough r n).length : ℝ) -
      (∑ i ∈ Finset.range n, ((r i).map (g i)).sum) / ((recordThrough r n).length : ℝ)| ≤ δ := by
  refine (record_average_error_by_time r f g (fun _ => δ) h).trans ?_
  rw [← Finset.sum_mul, record_total_length]
  by_cases he : (recordThrough r n).length = 0
  · simpa [he] using hδ
  · rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr he)]

/-- A coarse error bound suffices at the earliest times. Their cost is
proportional to the fraction of firings before the cutoff. -/
theorem record_average_error_split {d n m : ℕ} (r : ℕ → List (Site d))
    (f g : ℕ → Site d → ℝ) (hm : m ≤ n) {B ε : ℝ} (hε : 0 ≤ ε)
    (hearly : ∀ i < m, ∀ x ∈ r i, |f i x - g i x| ≤ B)
    (hlate : ∀ i < n, m ≤ i → ∀ x ∈ r i, |f i x - g i x| ≤ ε) :
    |(∑ i ∈ Finset.range n, ((r i).map (f i)).sum) / ((recordThrough r n).length : ℝ) -
      (∑ i ∈ Finset.range n, ((r i).map (g i)).sum) / ((recordThrough r n).length : ℝ)| ≤
      B * (((recordThrough r m).length : ℝ) / (recordThrough r n).length) + ε := by
  let δ (i : ℕ) := (if i < m then B else 0) + ε
  have he (i : ℕ) (hi : i < n) (x : Site d) (hx : x ∈ r i) : |f i x - g i x| ≤ δ i := by
    unfold δ
    by_cases h : i < m
    · rw [ite_eq_left h]
      exact (hearly i h x hx).trans (le_add_of_nonneg_right hε)
    · rw [ite_eq_right h, zero_add]
      exact hlate i hi (not_lt.mp h) x hx
  refine (record_average_error_by_time r f g δ he).trans ?_
  have hcut : (Finset.range n).filter (fun i => i < m) = Finset.range m := by
    ext i
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    exact and_iff_right_of_imp fun hi => lt_of_lt_of_le hi hm
  simp only [δ, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, ← Finset.sum_filter,
    hcut, ← Finset.sum_mul, record_total_length]
  rw [add_div, mul_comm _ B, mul_div_assoc]
  refine add_le_add le_rfl ?_
  by_cases hn : (recordThrough r n).length = 0
  · simpa [hn] using hε
  · rw [mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hn)]

end SandpileIntegration
