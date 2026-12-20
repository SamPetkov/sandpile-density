import PrefixLimit
import SpatialLimit

/-!
# The cumulative toppling measure at a fraction of terminal time

At a fixed positive time the prefix pile has its own natural radius. To
use one spatial coordinate system for all times, compare a fixed dilate
of a bounded continuous test with its actual dilate for that prefix.
Confinement bounds all arguments in the comparison by a single compact
ball, even when the location of the source varies with the pile size.
-/

open SandpileBall Filter Topology MeasureTheory BoundedContinuousFunction

namespace SandpileIntegration

private theorem prefix_dilation (d : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => t ^ (1 / (d : ℝ)) * (scale d n / scale d ⌊t * n⌋₊))
      atTop (𝓝 1) := by
  let a := t ^ (1 / (d : ℝ))
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have hs : Tendsto (fun n : ℕ => scale d ⌊t * n⌋₊ / scale d n) atTop (𝓝 a) := by
    refine ((prefix_ratio ht).rpow_const (Or.inl ht.ne')).congr fun n => ?_
    exact Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) _
  have he := (hs.inv₀ ha.ne').const_mul a
  rw [mul_inv_cancel₀ ha.ne'] at he
  simpa only [inv_div] using he

/-- Uniform closeness on the fixed compact ball, with no global uniform
continuity assumption on the test. -/
private theorem moving_test {d : ℕ} (φ : Space d →ᵇ ℝ) (K : ℝ) {k : ℕ → ℝ}
    (hk : Tendsto k atTop (𝓝 1)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ X : Space d, ‖X‖ ≤ K → |φ X - φ (k n • X)| < δ := by
  let R := max K 1
  have hR : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hc := (isCompact_closedBall (0 : Space d) (2 * R)).uniformContinuousOn_of_continuous
    φ.continuous.continuousOn
  obtain ⟨η, hη, hclose⟩ := Metric.uniformContinuousOn_iff.mp hc _ hδ
  filter_upwards [Metric.tendsto_nhds.mp hk (min 1 (η / R)) (by positivity)] with n hn
  intro X hx
  have hXR := hx.trans (le_max_left K 1)
  have hkn := (lt_min_iff.mp hn).1
  have hdist : dist (k n • X) X ≤ dist (k n) 1 * R := by
    rw [dist_eq_norm, dist_eq_norm, show k n • X - X = (k n - 1) • X by rw [sub_smul, one_smul], norm_smul]
    exact mul_le_mul_of_nonneg_left hXR (norm_nonneg _)
  have hh : dist (k n • X) X < R :=
    hdist.trans_lt (by simpa using mul_lt_mul_of_pos_right hkn hR)
  have hη' : dist (k n • X) X < η :=
    hdist.trans_lt ((lt_div_iff₀ hR).mp (lt_min_iff.mp hn).2)
  have h1 : X ∈ Metric.closedBall (0 : Space d) (2 * R) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have h2 : k n • X ∈ Metric.closedBall (0 : Space d) (2 * R) := by
    rw [Metric.mem_closedBall]
    refine (dist_triangle _ X _).trans ?_
    rw [dist_zero_right]
    linarith
  rw [← Real.dist_eq]
  exact hclose _ h1 _ h2 (by rw [dist_comm]; exact hη')

/-- All prefix firings are among the terminal firings. -/
private theorem le_full {d : ℕ} (r : ℕ → List (Site d)) {m n : ℕ} (h : m ≤ n) :
    firingCount (recordThrough r m) ≤ firingCount (recordThrough r n) := by
  have hm : Monotone (fun j => firingCount (recordThrough r j)) := by
    apply monotone_nat_of_le_succ
    intro j x
    rw [recordThrough, firingCount_append, Pi.add_apply]
    exact Nat.le_add_right _ _
  exact hm h

private theorem weighted_error {d n : ℕ} {ω : Config d} {o : Site d} {u v : Site d → ℕ}
    (hu : IsOdometer ω o n u) (hv : v ≤ u) (f g : Site d → ℝ) {δ : ℝ}
    (hclose : ∀ x, 0 < u x → |f x - g x| ≤ δ) :
    dist ((n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω, ((v x : ℝ) / scale d n ^ 2) * f x)
      ((n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω, ((v x : ℝ) / scale d n ^ 2) * g x) ≤
      δ * ((∑ᶠ x ∈ infiniteCluster ω, (u x : ℝ)) / (n * scale d n ^ 2)) := by
  classical
  let D := hu.finite_support.toFinset
  have hD (x : Site d) : x ∈ D ↔ 0 < u x := by
    unfold D
    rw [Set.Finite.mem_toFinset]
    exact Nat.pos_iff_ne_zero.symm
  have reduce (F : Site d → ℝ) (hf : ∀ x, u x = 0 → F x = 0) :
      (∑ᶠ x ∈ infiniteCluster ω, F x) = ∑ x ∈ D, F x := by
    refine finsum_mem_eq_sum_of_subset _ ?_
      (fun x hx => hu.mem_infiniteCluster_of_pos ((hD x).mp hx))
    intro x hx
    exact (hD x).mpr (Nat.pos_of_ne_zero fun h => hx.2 (hf x h))
  have hv₀ (x) (hx : u x = 0) : v x = 0 :=
    Nat.eq_zero_of_le_zero ((hv x).trans_eq hx)
  rw [reduce _ (fun x hx => by simp [hv₀ x hx]), reduce _ (fun x hx => by simp [hv₀ x hx]),
    reduce _ (fun x hx => by simp [hx]), Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹), ← Finset.sum_sub_distrib]
  have he : δ * ((∑ x ∈ D, (u x : ℝ)) / (n * scale d n ^ 2)) =
      (n : ℝ)⁻¹ * (∑ x ∈ D, ((u x : ℝ) / scale d n ^ 2) * δ) := by
    rw [← Finset.sum_mul, ← Finset.sum_div]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [he]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (v x : ℝ) / scale d n ^ 2)]
  exact mul_le_mul (div_le_div_of_nonneg_right (Nat.cast_le.mpr (hv x)) (sq_nonneg _))
    (hclose x ((hD x).mp hx)) (abs_nonneg _) (by positivity)

/-- Changing the mass normalization and the test argument inside a
single prefix. Here `m` is the prefix size and `n` the terminal size. -/
private theorem rescale_prefix {d m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (ω : Config d) (o : Site d) (v : Site d → ℕ) (φ : Space d →ᵇ ℝ) (a : ℝ) :
    ((m : ℝ) / n) ^ (1 + 2 / (d : ℝ)) *
      ((m : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω, ((v x : ℝ) / scale d m ^ 2) *
        φ (a • scaledPosition d o m x)) =
    (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω, ((v x : ℝ) / scale d n ^ 2) *
      φ ((a * (scale d n / scale d m)) • scaledPosition d o n x) := by
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hq : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsm := scale_pos d hm
  have hsn := scale_pos d hn
  have he (j : ℕ) : (j : ℝ) ^ (1 + 2 / (d : ℝ)) = (j : ℝ) * scale d j ^ 2 := by
    rw [Real.rpow_add_of_nonneg (Nat.cast_nonneg _) zero_le_one (by positivity),
      Real.rpow_one, show (2 : ℝ) / d = 1 / d * (↑(2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    rfl
  rw [Real.div_rpow hp.le hq.le, he, he, ← mul_assoc, mul_finsum_mem, mul_finsum_mem]
  refine finsum_mem_congr rfl fun x _ => ?_
  have hX : a • scaledPosition d o m x =
      (a * (scale d n / scale d m)) • scaledPosition d o n x := by
    unfold scaledPosition
    rw [smul_smul, smul_smul]
    congr 1
    field_simp
  rw [hX]
  field_simp

/-- The full count limit and the cumulative spatial measure of the first
`⌊t * n⌋₊` additions, both in final spatial units. The limit measure is
the dilate by `t ^ (1 / d)` of the unit-time profile, with its mass
multiplied by `t ^ (1 + 2 / d)`. The zero-time prefix is empty. -/
theorem ae_spatial_prefix (d : ℕ) (hd : 2 ≤ d) (p : unitInterval)
    (hpc : criticalProbability d < p) (hp : (p : ℝ) < 1) :
    ∃ κ : ℝ, IsHomogenizedDiffusivity d p κ ∧ ∃ ρ : ℝ, 0 < ρ ∧
      ∀ᵐ ω ∂(percolation d p),
        ∀ C : ℝ, 0 < C → ∀ (o : ℕ → Site d) (r : ℕ → ℕ → List (Site d)),
        (∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n ∧
          ∀ m < n,
            let η := finalConfig ω (pointMass (o n) m) (recordThrough (r n) m) +
              pointMass (o n) 1
            IsLegalSequence ω η (r n m) ∧ IsStable ω (finalConfig ω η (r n m))) →
        (∀ φ : Space d →ᵇ ℝ,
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
              (heights ω (o n) n (firingCount (recordThrough (r n) n)) x : ℝ) * φ (scaledPosition d (o n) n x))
            atTop (𝓝 (ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X))) ∧
        Tendsto (fun n : ℕ => ((recordThrough (r n) n).length : ℝ) / (n * scale d n ^ 2))
          atTop (𝓝 (ballRadius d ρ ^ 2 / (2 * (d + 2) * κ))) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ : Space d →ᵇ ℝ,
          Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
            ((firingCount (recordThrough (r n) ⌊t * n⌋₊) x : ℝ) / scale d n ^ 2) *
              φ (scaledPosition d (o n) n x)) atTop
            (𝓝 (t ^ (1 + 2 / (d : ℝ)) * (percolationProbability d p *
              ∫ X, odometerProfile d (percolationProbability d p * κ) ρ X *
                φ (t ^ (1 / (d : ℝ)) • X)))) := by
  obtain ⟨κ, hκ, ρ, hρ, ha⟩ := ae_spatial d hd p hpc hp
  have good := goodCubeEstimate hd hpc
  have hθ : 0 < percolationProbability d p := percolationProbability_pos (by omega) good
  obtain ⟨lam, _, hloc⟩ := local_density d hd p hpc hp κ hκ
  refine ⟨κ, hκ, ρ, hρ, ?_⟩
  filter_upwards [ha, ae_isGoodEnvironment hd good (densityTail_of_goodCube hd good)
    (greenFunctionEstimate hd hpc hp hκ) hloc] with ω hω hgood
  intro C hC o r hr
  let u (n : ℕ) := firingCount (recordThrough (r n) n)
  have hu : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧ ‖toEuclidean (o n)‖ ≤ C * scale d n ∧
      IsOdometer ω (o n) n (u n) :=
    hr.mono fun _ hn => ⟨hn.1, hn.2.1, (record_stabilization hn.2.2).1⟩
  have hmass := (hω C o u hu).2.1
  refine ⟨(hω C o u hu).1, ?_⟩
  constructor
  · refine hmass.congr' ?_
    filter_upwards [hr] with n hn
    exact congrArg (fun z : ℝ => z / (n * scale d n ^ 2)) (record_stabilization hn.2.2).2
  intro t ht φ
  have hα : 0 < 1 + 2 / (d : ℝ) := by positivity
  obtain ⟨ht, ht₁⟩ := ht
  rcases ht.eq_or_lt with rfl | ht
  · simp [recordThrough, firingCount, Real.zero_rpow hα.ne']
  let m (n : ℕ) := ⌊t * n⌋₊
  let v (n : ℕ) := firingCount (recordThrough (r n) (m n))
  let a := t ^ (1 / (d : ℝ))
  let k (n : ℕ) := a * (scale d n / scale d (m n))
  let ψ := φ.compContinuous ⟨fun X => a • X, by fun_prop⟩
  let F (j : ℕ) (z : Site d) (w : Site d → ℕ) :=
    (j : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω, ((w x : ℝ) / scale d j ^ 2) *
      ψ (scaledPosition d z j x)
  let A := percolationProbability d p * ∫ X,
    odometerProfile d (percolationProbability d p * κ) ρ X * φ (a • X)
  have hpart := prefix_record_limit (ω := ω) (c := A) F
    (fun D z w hz => (hω D z w hz).2.2 ψ) C hC o r hr ht ht₁
  have hm : Tendsto m atTop atTop :=
    tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ht)
  let test (n : ℕ) (s : ℝ) := (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
    ((v n x : ℝ) / scale d n ^ 2) * φ (s • scaledPosition d (o n) n x)
  have htest : Tendsto (fun n => test n (k n)) atTop (𝓝 (t ^ (1 + 2 / (d : ℝ)) * A)) := by
    refine (((prefix_ratio ht).rpow_const (Or.inr hα.le)).mul hpart).congr' ?_
    filter_upwards [hm.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop (0 : ℕ)] with n hm' hn
    exact rescale_prefix hm' hn ω (o n) (v n) φ a
  obtain ⟨K, hK⟩ := IsGoodEnvironment.confinement hd hκ.1 hθ hgood hu
  let B := ballRadius d ρ ^ 2 / (2 * ((d : ℝ) + 2) * κ) + 1
  have hB : 0 < B := by
    have hk : 0 < κ := hκ.1
    unfold B
    positivity
  have hlt : ∀ᶠ n in atTop,
      (∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ)) / (n * scale d n ^ 2) < B :=
    hmass.eventually (gt_mem_nhds (lt_add_one _))
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ := ε / 2 / B
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hu, hK, hlt, moving_test φ K (prefix_dilation d ht) δ hδ,
    Metric.tendsto_nhds.mp htest _ (half_pos hε)] with n hn hconf hb hclose hnear
  have hmn : m n ≤ n := by
    simpa only [one_mul, Nat.floor_natCast] using
      Nat.floor_mono (mul_le_mul_of_nonneg_right ht₁ (Nat.cast_nonneg n))
  refine lt_of_le_of_lt (dist_triangle _ (test n (k n)) _) ?_
  refine lt_of_lt_of_eq (add_lt_add ?_ hnear) (add_halves ε)
  have hv : v n ≤ u n := le_full (r n) hmn
  refine lt_of_le_of_lt (weighted_error hn.2.2 hv
    (fun x => φ (scaledPosition d (o n) n x))
    (fun x => φ (k n • scaledPosition d (o n) n x)) (δ := δ) ?_) ?_
  · intro x hx
    exact (hclose _ (hconf x (hn.2.2.pos_of_pos hx))).le
  · exact (mul_lt_mul_of_pos_left hb hδ).trans_eq (div_mul_cancel₀ _ hB.ne')

end SandpileIntegration
