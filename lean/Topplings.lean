import SandpilePercolationBall.Green.Symmetry
import SandpilePercolationBall.Sandpile.Torsion
import SandpilePercolationBall.Shape.Representation
import SandpilePercolationBall.Shape.TorsionEstimate
import SandpilePercolationBall.Shape.Theorem
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Counting topplings by the torsion of a finite set

Section 2 of *Where and when does a typical toppling occur?* uses the
Laplacian given by the sum of neighbours' values minus the value at the
vertex on each open bond. The upstream `laplacian` has the opposite sign.

In the first two identities any firing counts supported in the finite
cluster domain are allowed. The final heights may extend outside it.
For a legal stabilization the third identity counts the actual list,
including repetitions.
-/

open SandpileBall Filter Topology MeasureTheory BoundedContinuousFunction

namespace SandpileIntegration

variable {d : ℕ} {ω : Config d} {D : Finset (Site d)} {o : Site d} {n : ℕ}
    {u : Site d → ℕ}

/-- Summation by parts on a finite domain. The point source may lie outside
the domain, in which case its torsion is zero. -/
theorem sum_topplings_torsion (o : Site d) (n : ℕ)
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (hu : ∀ x ∉ D, u x = 0) :
    ∑ x ∈ D, (u x : ℝ) = n * torsion ω D o -
      ∑ x ∈ D, (heights ω o n u x : ℝ) * torsion ω D x := by
  have hL : ∀ x, laplacian ω (fun y => (u y : ℝ)) x =
      (pointMass o n x : ℝ) - heights ω o n u x := by
    intro x
    rw [show (fun y => (u y : ℝ)) = fun y => ((u y : ℤ) : ℝ) from rfl,
      laplacian_intCast_apply, laplacian_eq_pointMass_sub_heights, Int.cast_sub]
  have hsource : ∑ x ∈ D, (pointMass o n x : ℝ) * torsion ω D x =
      n * torsion ω D o := by
    rw [Finset.sum_eq_single o]
    · simp [pointMass]
    · intro x _ hxo
      rw [pointMass_apply_of_ne hxo, Int.cast_zero, zero_mul]
    · intro ho
      rw [torsion_eq_zero_of_notMem ho, mul_zero]
  calc
    _ = ∑ x ∈ D, (u x : ℝ) * laplacian ω (torsion ω D) x := by
        exact Finset.sum_congr rfl fun x hx => by rw [laplacian_torsion hD hx, mul_one]
    _ = ∑ x ∈ D, torsion ω D x * laplacian ω (fun y => (u y : ℝ)) x :=
        sum_mul_laplacian_comm (fun x hx => by rw [hu x hx, Nat.cast_zero])
          (fun _ hx => torsion_eq_zero_of_notMem hx)
    _ = ∑ x ∈ D, ((pointMass o n x : ℝ) * torsion ω D x -
        (heights ω o n u x : ℝ) * torsion ω D x) := by
        exact Finset.sum_congr rfl fun x _ => by rw [hL, mul_comm, sub_mul]
    _ = _ := by rw [Finset.sum_sub_distrib, hsource]

/-- The same identity with both sums over the whole infinite cluster, as in
the manuscript. Only the support of the odometer must be confined. -/
theorem cluster_topplings_torsion (o : Site d) (n : ℕ)
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (hu : ∀ x ∉ D, u x = 0) :
    ∑ᶠ x ∈ infiniteCluster ω, (u x : ℝ) = n * torsion ω D o -
      ∑ᶠ x ∈ infiniteCluster ω, (heights ω o n u x : ℝ) * torsion ω D x := by
  have restrict_sum (f : Site d → ℝ) (hf : ∀ x ∉ D, f x = 0) :
      ∑ᶠ x ∈ infiniteCluster ω, f x = ∑ x ∈ D, f x := by
    rw [finsum_mem_def]
    have he : (infiniteCluster ω).indicator f = f := by
      funext x
      by_cases hx : x ∈ infiniteCluster ω
      · exact Set.indicator_of_mem hx _
      · rw [Set.indicator_of_notMem hx, hf x (fun hxD => hx (hD hxD))]
    rw [he]
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    by_contra h
    exact hx (hf x h)
  rw [restrict_sum (fun x => (u x : ℝ)) (fun x hx => by rw [hu x hx, Nat.cast_zero]),
    restrict_sum (fun x => (heights ω o n u x : ℝ) * torsion ω D x)
      (fun x hx => by rw [torsion_eq_zero_of_notMem hx, mul_zero])]
  exact sum_topplings_torsion o n hD hu

/-- Summing the firing counts gives the number of entries, with repetitions. -/
theorem sum_firingCount_eq_length {xs : List (Site d)} (hxs : ∀ x ∈ xs, x ∈ D) :
    ∑ x ∈ D, firingCount xs x = xs.length := by
  induction xs with
  | nil => simp [firingCount]
  | cons y ys ih =>
    have hy : y ∈ D := hxs y List.mem_cons_self
    have hys : ∀ x ∈ ys, x ∈ D := fun x hx => hxs x (List.mem_cons_of_mem _ hx)
    simp only [firingCount_cons, Pi.add_apply, Finset.sum_add_distrib, ih hys,
      List.length_cons]
    simp [hy]

/-- The full length of a legal stabilization, obtained from its final grains.
The list can be any legal order yielding the given odometer. -/
theorem length_topplings_torsion (hu : IsOdometer ω o n u)
    {xs : List (Site d)} (hlegal : IsLegalSequence ω (pointMass o n) xs)
    (hstable : IsStable ω (finalConfig ω (pointMass o n) xs))
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (hs : ∀ x ∉ D, u x = 0) :
    (xs.length : ℝ) = n * torsion ω D o -
      ∑ x ∈ D, (heights ω o n u x : ℝ) * torsion ω D x := by
  have he : u = firingCount xs := hu.unique ⟨xs, hlegal, hstable, rfl⟩
  have hxs : ∀ x ∈ xs, x ∈ D := by
    intro x hx
    by_contra h
    exact (firingCount_eq_zero_iff.mp (he ▸ hs x h)) hx
  rw [← sum_topplings_torsion o n hD hs, he, ← sum_firingCount_eq_length hxs,
    Nat.cast_sum]

/-- Replacing the exit time by a profile with uniform error `δ` costs
at most `2 n δ` in the total count. An additive constant cancels by
conservation. There is no confinement hypothesis on the final grains. -/
theorem topplings_error (hu : IsOdometer ω o n u) (ho : o ∈ infiniteCluster ω)
    (hD : (D : Set (Site d)) ⊆ infiniteCluster ω) (hs : ∀ x ∉ D, u x = 0)
    {A δ : ℝ} (f : Site d → ℝ) (hf : f o = 0)
    (hτ : ∀ x ∈ infiniteCluster ω, |torsion ω D x - (A - f x)| ≤ δ) :
    |(∑ᶠ x ∈ infiniteCluster ω, (u x : ℝ)) -
      ∑ᶠ x ∈ infiniteCluster ω, (heights ω o n u x : ℝ) * f x| ≤ n * (2 * δ) := by
  obtain ⟨S, hS, _, hη⟩ := hu.exists_finset_heights ho
  let η : Site d → ℝ := fun x => (heights ω o n u x : ℝ)
  have hmass : ∑ x ∈ S, η x = n := by
    unfold η
    rw [← Int.cast_sum, hu.sum_heights hη, Int.cast_natCast]
  have restrict_sum (g : Site d → ℝ) :
      ∑ᶠ x ∈ infiniteCluster ω, (heights ω o n u x : ℝ) * g x =
        ∑ x ∈ S, η x * g x := by
    rw [hu.finsum_mem_infiniteCluster_heights_mul ho g]
    refine finsum_eq_sum_of_support_subset _ fun x hx => ?_
    by_contra h
    exact hx (by simp [hη x h])
  have herr : ∀ x ∈ S, |torsion ω D o - torsion ω D x - f x| ≤ 2 * δ := by
    intro x hx
    have h₀ := hτ o ho
    rw [hf, sub_zero] at h₀
    rw [show torsion ω D o - torsion ω D x - f x =
      (torsion ω D o - A) - (torsion ω D x - (A - f x)) by ring, two_mul]
    exact (abs_sub _ _).trans (add_le_add h₀ (hτ x (hS hx)))
  rw [cluster_topplings_torsion o n hD hs, restrict_sum, restrict_sum]
  calc
    _ = |∑ x ∈ S, η x * (torsion ω D o - torsion ω D x - f x)| := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass]
    _ ≤ ∑ x ∈ S, |η x * (torsion ω D o - torsion ω D x - f x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ S, η x * (2 * δ) := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hηx : 0 ≤ η x := by
          unfold η
          exact_mod_cast hu.heights_nonneg x
        rw [abs_mul, abs_of_nonneg hηx]
        exact mul_le_mul_of_nonneg_left (herr x hx) hηx
    _ = _ := by rw [← Finset.sum_mul, hmass]

/-- At every admissible scale in the upstream torsion estimate, the
number of topplings is within `2 n ε r²` of the weighted second moment
of the stabilized grains. Truncation permits grains outside the ball. -/
theorem eventually_topplings_second_moment (hd : 2 ≤ d) {θ κ : ℝ}
    (hκ : 0 < κ) (hθ : 0 < θ) (hgreen : HasGreenInput d (θ * κ) ω)
    (hdensity : HasDensityInput d θ ω) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ C₀ ε : ℝ, 0 < ε → ∀ᶠ l : ℕ in atTop,
      ∀ o ∈ infiniteCluster ω, (∀ i, (|o i| : ℝ) ≤ (l : ℝ) ^ C₀) →
      ∀ r : ℝ, Real.log l ^ C₂ ≤ r → r ≤ (l : ℝ) ^ C₀ →
      ∀ (n : ℕ) (u : Site d → ℕ), IsOdometer ω o n u →
      (∀ x ∉ clusterBall ω o r, u x = 0) →
      |(∑ᶠ x ∈ infiniteCluster ω, (u x : ℝ)) -
        ∑ᶠ x ∈ infiniteCluster ω, (heights ω o n u x : ℝ) *
          (min (r ^ 2) (dist (toEuclidean x) (toEuclidean o) ^ 2) / (2 * d * κ))| ≤
          n * (2 * (ε * r ^ 2)) := by
  obtain ⟨C₂, hC₂, ht⟩ := torsion_estimate_of_hasGreenInput hd hκ hθ hgreen hdensity
  refine ⟨C₂, hC₂, fun C₀ ε hε => ?_⟩
  filter_upwards [ht C₀ ε hε] with l hl
  intro o ho hbox r hr₁ hr₂ n u hu hs
  refine topplings_error hu ho (fun _ hx => (mem_clusterBall.mp hx).1) hs
    (A := r ^ 2 / (2 * d * κ))
    (fun x => min (r ^ 2) (dist (toEuclidean x) (toEuclidean o) ^ 2) / (2 * d * κ))
    ?_ ?_
  · simp [min_eq_right (sq_nonneg r)]
  intro x hx
  have he : r ^ 2 - min (r ^ 2) (dist (toEuclidean x) (toEuclidean o) ^ 2) =
      max 0 (r ^ 2 - dist (toEuclidean x) (toEuclidean o) ^ 2) := by
    rcases le_total (r ^ 2) (dist (toEuclidean x) (toEuclidean o) ^ 2) with h | h
    · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
    · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
  rw [← sub_div, he]
  exact hl o hbox r hr₁ hr₂ x hx

/-- The first equality in (second) of Section 2. Integrating a bounded
test against the grains counts all the topplings, including those near
the pole. Sources may move on the scale of the pile. -/
theorem tendsto_total_topplings (hd : 2 ≤ d) {p : unitInterval} {κ lam ρ : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam) (hθ : 0 < percolationProbability d p)
    (hρ : ρ = percolationProbability d p * lam) (hω : IsGoodEnvironment d p κ lam ω)
    (C : ℝ) (o : ℕ → Site d) (u : ℕ → Site d → ℕ)
    (hseq : ∀ᶠ n in atTop, o n ∈ infiniteCluster ω ∧
      ‖toEuclidean (o n)‖ ≤ C * scale d n ∧ IsOdometer ω (o n) n (u n)) :
    Tendsto (fun n : ℕ => (∑ᶠ x ∈ infiniteCluster ω, (u n x : ℝ)) /
      (n * scale d n ^ 2)) atTop
      (𝓝 (ρ * ∫ X in Metric.ball (0 : Space d) (ballRadius d ρ),
        ‖X‖ ^ 2 / (2 * d * κ))) := by
  obtain ⟨K, hK⟩ := IsGoodEnvironment.confinement hd hκ hθ hω hseq
  let B := max K (max (ballRadius d ρ) 0) + 1
  have hKB : K < B := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have hbB : ballRadius d ρ < B :=
    lt_add_of_le_of_pos ((le_max_left _ _).trans (le_max_right _ _)) one_pos
  have hB : 0 < B :=
    lt_add_of_le_of_pos ((le_max_right _ _).trans (le_max_right _ _)) one_pos
  -- Truncate the quadratic outside a fixed ball to get a bounded test.
  let ψ : C(Space d, ℝ) := ⟨fun X => min (B ^ 2) (‖X‖ ^ 2) / (2 * d * κ), by fun_prop⟩
  have hψ (X : Space d) : 0 ≤ ψ X ∧ ψ X ≤ B ^ 2 / (2 * d * κ) := by
    change 0 ≤ min (B ^ 2) (‖X‖ ^ 2) / (2 * d * κ) ∧ _
    exact ⟨by positivity, div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)⟩
  let φ : Space d →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ψ (B ^ 2 / (2 * d * κ))
    fun X Y => by
      rw [Real.dist_eq]
      exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hψ Y).1).trans (hψ X).2,
        (sub_le_self _ (hψ X).1).trans (hψ Y).2⟩
  have heq : (∫ X in Metric.ball (0 : Space d) (ballRadius d ρ), φ X) =
      ∫ X in Metric.ball (0 : Space d) (ballRadius d ρ), ‖X‖ ^ 2 / (2 * d * κ) := by
    refine setIntegral_congr_fun measurableSet_ball fun X hx => ?_
    have hX : ‖X‖ ≤ B := (mem_ball_zero_iff.mp hx).le.trans hbB.le
    change min (B ^ 2) (‖X‖ ^ 2) / (2 * d * κ) = _
    rw [min_eq_right (pow_le_pow_left₀ (norm_nonneg X) hX 2)]
  rw [← heq]
  have hweak := (shape_of_isGoodEnvironment hd hκ hlam hθ hρ hω C o u hseq).1 φ
  obtain ⟨C₂, _, ht⟩ :=
    eventually_topplings_second_moment hd hκ hθ hω.green hω.density
  -- Use the polylogarithmic estimate with l = n and r = B R.
  have hd0 : d ≠ 0 := by omega
  have hlog : Tendsto (fun n : ℕ => Real.log n ^ C₂ / scale d n) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_rpow_atTop C₂ (by positivity : 0 < 1 / (d : ℝ))).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ := ε / (4 * B ^ 2)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [hseq, hK, ht 2 δ hδ, hlog.eventually (gt_mem_nhds hB),
      (tendsto_scale_atTop hd0).eventually_ge_atTop 1,
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (max C B),
      eventually_gt_atTop (0 : ℕ), Metric.tendsto_nhds.mp hweak (ε / 2) (half_pos hε)]
    with n hn hconf htors hlo hR₁ hpoly hn₀ hclose
  obtain ⟨ho, hbox, hu⟩ := hn
  have hR : 0 < scale d n := scale_pos d hn₀
  have hnR : 0 < (n : ℝ) * scale d n ^ 2 := by positivity
  have hRn : scale d n ≤ (n : ℝ) := calc
    _ = scale d n ^ 1 := (pow_one _).symm
    _ ≤ scale d n ^ d := pow_le_pow_right₀ hR₁ (by omega)
    _ = _ := scale_pow hd0 n
  have hupper : max C B * scale d n ≤ (n : ℝ) ^ (2 : ℝ) := by
    rw [Real.rpow_two, sq]
    exact mul_le_mul hpoly hRn hR.le (Nat.cast_nonneg _)
  have horigin (i : Fin d) : (|(o n) i| : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := calc
    _ = ‖toEuclidean (o n) i‖ := by rw [toEuclidean_apply, Real.norm_eq_abs]
    _ ≤ ‖toEuclidean (o n)‖ := PiLp.norm_apply_le _ _
    _ ≤ C * scale d n := hbox
    _ ≤ _ := (mul_le_mul_of_nonneg_right (le_max_left C B) hR.le).trans hupper
  have hs : ∀ x ∉ clusterBall ω (o n) (B * scale d n), u n x = 0 := by
    intro x hx
    by_contra hne
    have hpos := hu.pos_of_pos (Nat.pos_of_ne_zero hne)
    have hdist := (hconf x hpos).trans_lt hKB
    rw [norm_scaledPosition, div_lt_iff₀ hR] at hdist
    exact hx (mem_clusterBall.mpr ⟨hu.mem_infiniteCluster_of_pos_add ho hpos, hdist⟩)
  have herr := htors (o n) ho horigin (B * scale d n) ((div_lt_iff₀ hR).mp hlo).le
    ((mul_le_mul_of_nonneg_right (le_max_right C B) hR.le).trans hupper) n (u n) hu hs
  let W := (n : ℝ)⁻¹ * ∑ᶠ x ∈ infiniteCluster ω,
    (heights ω (o n) n (u n) x : ℝ) * φ (scaledPosition d (o n) n x)
  have hw :
      (∑ᶠ x ∈ infiniteCluster ω, (heights ω (o n) n (u n) x : ℝ) *
        (min ((B * scale d n) ^ 2) (dist (toEuclidean x) (toEuclidean (o n)) ^ 2) /
          (2 * d * κ))) = (n * scale d n ^ 2) * W := by
    unfold W
    rw [← mul_assoc, show (n : ℝ) * scale d n ^ 2 * (n : ℝ)⁻¹ = scale d n ^ 2 by
      rw [mul_comm (n : ℝ), mul_assoc, mul_inv_cancel₀ (by positivity), mul_one],
      mul_finsum_mem]
    refine finsum_mem_congr rfl fun x _ => ?_
    change _ = scale d n ^ 2 * ((heights ω (o n) n (u n) x : ℝ) *
      (min (B ^ 2) (‖scaledPosition d (o n) n x‖ ^ 2) / (2 * d * κ)))
    have hm : min ((B * scale d n) ^ 2) (dist (toEuclidean x) (toEuclidean (o n)) ^ 2) =
        scale d n ^ 2 * min (B ^ 2) (‖scaledPosition d (o n) n x‖ ^ 2) := by
      rw [norm_scaledPosition, div_pow, mul_min_of_nonneg _ _ (sq_nonneg _),
        mul_div_cancel₀ _ (pow_ne_zero 2 hR.ne'), mul_pow, mul_comm (B ^ 2)]
    rw [hm]
    ring
  rw [hw] at herr
  refine lt_of_le_of_lt (dist_triangle _ W _) ?_
  refine lt_of_lt_of_eq (add_lt_add_of_le_of_lt ?_ hclose) (add_halves ε)
  have he (L : ℝ) : L / (n * scale d n ^ 2) - W =
      (L - (n * scale d n ^ 2) * W) / (n * scale d n ^ 2) := by
    rw [sub_div, mul_div_cancel_left₀ W hnR.ne']
  rw [Real.dist_eq, he, abs_div, abs_of_pos hnR, div_le_iff₀ hnR]
  refine herr.trans_eq ?_
  unfold δ
  field_simp
  ring

/-- The second moment constant in the toppling law. -/
theorem integral_topplings_ball (hd : 2 ≤ d) {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) :
    (ρ * ∫ X in Metric.ball (0 : Space d) (ballRadius d ρ),
      ‖X‖ ^ 2 / (2 * d * κ)) = ballRadius d ρ ^ 2 / (2 * (d + 2) * κ) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let b := ballRadius d ρ
  have hb : 0 < b := ballRadius_pos hρ
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let f : ℝ → ℝ := fun t => if t < b then t ^ 2 else 0
  have hi : (∫ X in Metric.ball (0 : Space d) b, ‖X‖ ^ 2) =
      ∫ X : Space d, f ‖X‖ := by
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X => ?_)
    simp [f, Set.indicator]
  have hr : (∫ t in Set.Ioi (0 : ℝ), t ^ (d - 1) • f t) =
      b ^ (d + 2) / ((d : ℝ) + 2) := by
    have hg : (fun t : ℝ => t ^ (d - 1) • f t) =
        (Set.Iio b).indicator (fun t => t ^ (d + 1)) := by
      funext t
      by_cases ht : t < b
      · rw [Set.indicator_of_mem (show t ∈ Set.Iio b from ht)]
        simp only [f, ite_eq_left ht, smul_eq_mul, ← pow_add,
          show d - 1 + 2 = d + 1 by omega]
      · simp [Set.indicator, ht, f]
    rw [hg, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le,
      integral_pow, zero_pow (by omega : d + 1 + 1 ≠ 0), sub_zero]
    push_cast
    ring
  have hdim : Module.finrank ℝ (Space d) = d := by simp [Space]
  rw [integral_div, hi, integral_fun_norm_addHaar, hdim, hr, nsmul_eq_mul, smul_eq_mul]
  change ρ * ((d * (unitBallVolume d * (b ^ (d + 2) / ((d : ℝ) + 2)))) /
    (2 * d * κ)) = b ^ 2 / (2 * (d + 2) * κ)
  have he := unitBallVolume_mul_mul_ballRadius_pow (d := d) (by omega) hρ
  rw [pow_add]
  field_simp
  unfold b
  linear_combination he

#print axioms sum_topplings_torsion
#print axioms cluster_topplings_torsion
#print axioms sum_firingCount_eq_length
#print axioms length_topplings_torsion
#print axioms topplings_error
#print axioms eventually_topplings_second_moment
#print axioms tendsto_total_topplings
#print axioms integral_topplings_ball

end SandpileIntegration
