import PrefixLimit

/-!
# The time of a toppling in a completed record

Count a firing once each time it appears in the concatenated avalanche
lists. Its addition index is at most `t * n` precisely when it belongs
to the prefix through `⌊t * n⌋₊` additions. The source of that prefix
is the terminal source for the row, even when it varies with `n`.
-/

open SandpileBall Filter Topology MeasureTheory

namespace SandpileIntegration

private theorem scale_count (d n : ℕ) :
    (n : ℝ) * scale d n ^ 2 = (n : ℝ) ^ (1 + 2 / (d : ℝ)) := by
  rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg _) zero_le_one (by positivity),
    Real.rpow_one, show (2 : ℝ) / d = 1 / d * (↑(2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  rfl

/-- The time marginal in the first corollary of the manuscript. Almost
surely, for all moving sources in the indicated range, all choices of
legal histories and every `t ∈ [0,1]`, the fraction of topplings in
the first `⌊t * n⌋₊` additions tends to `t ^ (1 + 2 / d)`. -/
theorem ae_record_time_cdf (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂(percolation d p),
      ∀ C : ℝ, 0 < C → ∀ (o : ℕ → Site d) (r : ℕ → ℕ → List (Site d)),
      (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n ∧
        ∀ m < n,
          let η := finalConfig ω (pointMass (o n) m) (recordThrough (r n) m) +
            pointMass (o n) 1
          IsLegalSequence ω η (r n m) ∧ IsStable ω (finalConfig ω η (r n m))) →
      (∀ᶠ n in atTop, 0 < (recordThrough (r n) n).length) ∧
      ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
        Tendsto (fun n : ℕ => ((recordThrough (r n) ⌊t * n⌋₊).length : ℝ) /
          (recordThrough (r n) n).length) atTop (𝓝 (t ^ (1 + 2 / (d : ℝ)))) := by
  obtain ⟨κ, hκ, ρ, hρ, ha⟩ := ae_total_topplings d hd p hpc hp
  let c := ballRadius d ρ ^ 2 / (2 * ((d : ℝ) + 2) * κ)
  let α := 1 + 2 / (d : ℝ)
  have hc : 0 < c := by
    have hb : 0 < ballRadius d ρ := ballRadius_pos hρ
    have hk : 0 < κ := hκ.1
    unfold c
    positivity
  have hα : 0 < α := by unfold α; positivity
  filter_upwards [ha] with ω hω
  intro C hC o r hr
  let L (n j : ℕ) : ℝ := (recordThrough (r n) j).length
  let F (n : ℕ) (_ : Site d) (u : Site d → ℕ) :=
    (∑ᶠ y ∈ infiniteCluster ω, (u y : ℝ)) / (n * scale d n ^ 2)
  have hpart {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) :
      Tendsto (fun n : ℕ => L n ⌊s * n⌋₊ / (⌊s * n⌋₊ : ℝ) ^ α) atTop (𝓝 c) := by
    refine (prefix_record_limit (ω := ω) (c := c) F (fun D z u h => (hω D z u h).2)
      C hC o r hr hs hs₁).congr' ?_
    filter_upwards [hr] with n hn
    have hmn : ⌊s * n⌋₊ ≤ n := by
      simpa only [one_mul, Nat.floor_natCast] using
        Nat.floor_mono (mul_le_mul_of_nonneg_right hs₁ (Nat.cast_nonneg n))
    have hlu := (record_stabilization (n := ⌊s * n⌋₊) (r := r n) (ω := ω) (o := o n)
      (fun i hi => hn.2.2 i (lt_of_lt_of_le hi hmn))).2
    unfold F L α
    rw [hlu, scale_count]
  have hfull : Tendsto (fun n : ℕ => L n n / (n : ℝ) ^ α) atTop (𝓝 c) := by
    simpa only [one_mul, Nat.floor_natCast] using hpart one_pos le_rfl
  constructor
  · filter_upwards [hfull.eventually (lt_mem_nhds hc)] with n hn
    have hpos : 0 < L n n := (div_pos_iff.mp hn).elim (fun h => h.1)
      (fun h => absurd h.2 (not_lt.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) α)))
    exact Nat.cast_pos.mp hpos
  intro t ht
  change Tendsto (fun n : ℕ => L n ⌊t * n⌋₊ / L n n) atTop (𝓝 (t ^ α))
  obtain ⟨ht, ht₁⟩ := ht
  rcases ht.eq_or_lt with rfl | ht
  · simp [L, recordThrough, Real.zero_rpow hα.ne']
  let m (n : ℕ) := ⌊t * n⌋₊
  have hp' : Tendsto (fun n : ℕ => t * (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop ht
  have hm : Tendsto m atTop atTop := tendsto_nat_floor_atTop.comp hp'
  have hlim := ((hpart ht ht₁).div hfull hc.ne').mul
    ((prefix_ratio ht).rpow_const (Or.inr hα.le))
  rw [div_self hc.ne', one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hm.eventually (eventually_gt_atTop 0),
    eventually_gt_atTop (0 : ℕ)] with n hm₀ hn₀
  change L n (m n) / (m n : ℝ) ^ α / (L n n / (n : ℝ) ^ α) *
    ((m n : ℝ) / n) ^ α = L n (m n) / L n n
  rw [Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  have hn : (n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn₀) _).ne'
  have hmp : (m n : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hm₀) _).ne'
  field_simp

/-- The prefix length counts exactly the firings whose addition index
falls in the specified initial interval of scaled time. Lists may include
the same site more than once. -/
theorem record_time_count {d n : ℕ} (r : ℕ → List (Site d))
    (hn : 0 < n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∑ i ∈ (Finset.range n).filter (fun i : ℕ => ((i : ℝ) + 1) / n ≤ t), (r i).length) =
      (recordThrough r ⌊t * n⌋₊).length := by
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hb : ⌊t * n⌋₊ ≤ n := by
    simpa only [one_mul, Nat.floor_natCast] using
      Nat.floor_mono (mul_le_mul_of_nonneg_right ht.2 hp.le)
  have he : (Finset.range n).filter (fun i : ℕ => ((i : ℝ) + 1) / n ≤ t) =
      Finset.range ⌊t * n⌋₊ := by
    ext i
    have hiff : ((i : ℝ) + 1) / n ≤ t ↔ i < ⌊t * n⌋₊ := by
      rw [div_le_iff₀ hp, ← Nat.succ_le_iff, Nat.le_floor_iff (mul_nonneg ht.1 hp.le),
        Nat.cast_succ]
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, hiff]
    exact and_iff_right_of_imp fun hi => lt_of_lt_of_le hi hb
  rw [he]
  suffices hh : ∀ j, (∑ i ∈ Finset.range j, (r i).length) = (recordThrough r j).length from hh _
  intro j
  induction j with
  | zero => simp [recordThrough]
  | succ j ih => rw [Finset.sum_range_succ, ih, recordThrough, List.length_append]

private theorem uniform_cdf {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF : ∀ n, Monotone (F n)) (hf : Continuous f)
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => F n t) atTop (𝓝 (f t))) :
    TendstoUniformlyOn F f atTop (Set.Icc (0 : ℝ) 1) := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc,
    Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  have hε' : 0 < ε / 3 := by positivity
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp
    (hf.continuousWithinAt (s := Set.Icc (0 : ℝ) 1) (x := x)) _ hε'
  let a := max 0 (x - δ / 2)
  let b := min 1 (x + δ / 2)
  have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [hx.2])⟩
  have hb : b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (by linarith [hx.1]), min_le_left _ _⟩
  have hax : dist a x < δ := by
    rw [Real.dist_eq, abs_lt]
    unfold a
    constructor
    · linarith [le_max_right (0 : ℝ) (x - δ / 2)]
    · rw [sub_lt_iff_lt_add, max_lt_iff]
      constructor <;> linarith [hx.1]
  have hbx : dist b x < δ := by
    rw [Real.dist_eq, abs_lt]
    unfold b
    constructor
    · rw [lt_sub_iff_add_lt, lt_min_iff]
      constructor <;> linarith [hx.2]
    · linarith [min_le_right (1 : ℝ) (x + δ / 2)]
  have hfa := hclose ha hax
  have hfb := hclose hb hbx
  refine ⟨Metric.ball x (δ / 2) ∩ Set.Icc (0 : ℝ) 1,
    by rw [Set.inter_comm]; exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ (by positivity)), ?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (h a ha) _ hε',
    Metric.tendsto_nhds.mp (h b hb) _ hε'] with n han hbn
  intro t ht
  have htx := Metric.mem_ball.mp ht.1
  have hft := hclose ht.2 (htx.trans (half_lt_self hδ))
  rw [Real.dist_eq, abs_lt] at htx
  have hat : a ≤ t := max_le ht.2.1 (by linarith [htx.1])
  have htb : t ≤ b := le_min ht.2.2 (by linarith [htx.2])
  rw [Real.dist_eq, abs_lt] at hfa hfb hft han hbn ⊢
  constructor
  · linarith [(hF n htb)]
  · linarith [(hF n hat)]

/-- The probability of sampling an addition in `[0,t]` under the uniform
distribution on the list of firings. The assertion is simultaneous in
all source locations, all legal completed records, and all cutoffs.
In particular, no error depends on a chosen history or cutoff. -/
theorem ae_uniform_record_time (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∀ᵐ ω ∂(percolation d p), ∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, ∀ o ∈ infiniteCluster ω, ‖toEuclidean o‖ ≤ C * scale d n →
      ∀ r : ℕ → List (Site d),
        (∀ m < n,
          let η := finalConfig ω (pointMass o m) (recordThrough r m) + pointMass o 1
          IsLegalSequence ω η (r m) ∧ IsStable ω (finalConfig ω η (r m))) →
        0 < (recordThrough r n).length ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          |((∑ i ∈ (Finset.range n).filter (fun i : ℕ => ((i : ℝ) + 1) / n ≤ t),
            (r i).length : ℕ) : ℝ) / (recordThrough r n).length - t ^ (1 + 2 / (d : ℝ))| < ε := by
  filter_upwards [ae_record_time_cdf d hd p hpc hp] with ω hω
  intro C hC ε hε
  by_cases hne : (infiniteCluster ω).Nonempty
  swap
  · exact Eventually.of_forall fun _ _ ho => absurd ⟨_, ho⟩ hne
  obtain ⟨o₀, ho₀⟩ := hne
  obtain ⟨r₀, hr₀⟩ := exists_addition_record ω o₀
  let X := Site d × (ℕ → List (Site d))
  let P (n : ℕ) (x : X) := x.1 ∈ infiniteCluster ω ∧
    ‖toEuclidean x.1‖ ≤ C * scale d n ∧
    ∀ m < n,
      let η := finalConfig ω (pointMass x.1 m) (recordThrough x.2 m) + pointMass x.1 1
      IsLegalSequence ω η (x.2 m) ∧ IsStable ω (finalConfig ω η (x.2 m))
  let F (n : ℕ) (x : X) (t : ℝ) :=
    ((recordThrough x.2 ⌊t * n⌋₊).length : ℝ) / (recordThrough x.2 n).length
  let f (t : ℝ) := t ^ (1 + 2 / (d : ℝ))
  let Q (n : ℕ) (x : X) := 0 < (recordThrough x.2 n).length ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (f t) (F n x t) < ε
  have h₀ : ∀ᶠ n in atTop, P n (o₀, r₀) := by
    have hh := (tendsto_scale_atTop (d := d) (by omega)).const_mul_atTop hC
    filter_upwards [hh.eventually_ge_atTop ‖toEuclidean o₀‖] with n hn
    exact ⟨ho₀, hn, fun m _ => hr₀ m⟩
  have hall (x : ℕ → X) (hx : ∀ᶠ n in atTop, P n (x n)) : ∀ᶠ n in atTop, Q n (x n) := by
    obtain ⟨hpos, hc⟩ := hω C hC (fun n => (x n).1) (fun n => (x n).2) hx
    have hm (n : ℕ) : Monotone (F n (x n)) := by
      have hl : Monotone (fun j => (recordThrough (x n).2 j).length) := by
        apply monotone_nat_of_le_succ
        intro j
        simp [recordThrough]
      intro a b hab
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (hl (Nat.floor_mono (mul_le_mul_of_nonneg_right hab
          (Nat.cast_nonneg n))))) (Nat.cast_nonneg _)
    have hf : Continuous f := continuous_id.rpow_const (fun _ => Or.inr (by positivity))
    have hu := uniform_cdf (F := fun n => F n (x n)) hm hf hc
    exact hpos.and (Metric.tendstoUniformlyOn_iff.mp hu ε hε)
  filter_upwards [eventually_over_choices P Q _ h₀ hall, eventually_gt_atTop (0 : ℕ)]
    with n hn hn₀
  intro o ho hb r hr
  obtain ⟨hpos, hlim⟩ := hn (o, r) ⟨ho, hb, hr⟩
  refine ⟨hpos, fun t ht => ?_⟩
  rw [record_time_count r hn₀ ht, ← Real.dist_eq, dist_comm]
  exact hlim t ht

end SandpileIntegration
