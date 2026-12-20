import Topplings
import SandpilePercolationBall.Continuum.Identification
import SandpilePercolationBall.Continuum.BallPotential

/-!
# Total mass of the continuum odometer

In Section 3 of *Where and when does a typical toppling occur?*, the
odometer profile at unit time has a singularity at the source. Its weak
Poisson equation allows a test equal to the squared norm inside the ball.
The source evaluates that test to zero. The remaining term is the second
moment already evaluated in `integral_topplings_ball`.
-/

open MeasureTheory SandpileBall Laplacian InnerProductSpace Metric Filter Topology

namespace SandpileIntegration

variable {d : ℕ}

/-- The compactly supported profile is integrable even at the pole. -/
theorem integrable_odometerProfile (hd : 2 ≤ d) {ρ : ℝ} (hρ : 0 < ρ) (a : ℝ) :
    Integrable (odometerProfile d a ρ) := by
  have h := (locallyIntegrable_odometerProfile hd hρ a).integrableOn_isCompact
    (isCompact_closedBall (0 : Space d) (ballRadius d ρ))
  refine (h.integrable_indicator measurableSet_closedBall).congr
    (Filter.Eventually.of_forall fun X => ?_)
  by_cases hX : X ∈ closedBall (0 : Space d) (ballRadius d ρ)
  · exact Set.indicator_of_mem hX _
  · rw [Set.indicator_of_notMem hX]
    rw [mem_closedBall, dist_zero_right, not_le] at hX
    exact (odometerProfile_of_ballRadius_le hX.le).symm

/-- At time one, the cluster density times the integral of the odometer
equals the limiting count per unit of mass and squared length. -/
theorem integral_odometerProfile (hd : 2 ≤ d) {θ κ ρ : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ) (hρ : 0 < ρ) :
    θ * (∫ X, odometerProfile d (θ * κ) ρ X) =
      ballRadius d ρ ^ 2 / (2 * (d + 2) * κ) := by
  let b := ballRadius d ρ
  have hb : 0 < b := ballRadius_pos hρ
  let χ : ContDiffBump (0 : Space d) := ⟨b, b + 1, hb, by linarith⟩
  let φ : Space d → ℝ := fun X => χ X * ‖X‖ ^ 2
  have hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ := χ.contDiff.mul (contDiff_norm_sq ℝ)
  have hc : HasCompactSupport φ := χ.hasCompactSupport.mul_right
  have he : Set.EqOn φ (fun Y => ‖Y‖ ^ 2) (ball (0 : Space d) b) := fun Y hY => by
    simp [φ, χ.one_of_mem_closedBall (ball_subset_closedBall hY)]
  have hs : (fun X => odometerProfile d (θ * κ) ρ X * (θ * κ * Δ φ X)) =
      fun X => odometerProfile d (θ * κ) ρ X * (θ * κ * (2 * d)) := by
    funext X
    by_cases hX : X ∈ ball (0 : Space d) b
    · have hloc : φ =ᶠ[𝓝 X] fun Y => ‖Y‖ ^ 2 := eventuallyEq_of_mem (isOpen_ball.mem_nhds hX) he
      rw [(laplacian_congr_nhds hloc).eq_of_nhds, laplacian_norm_sq]
      simp [Space]
    · rw [mem_ball, dist_zero_right, not_lt] at hX
      rw [odometerProfile_of_ballRadius_le hX, zero_mul, zero_mul]
  have hi : (fun X => (ball (0 : Space d) b).indicator (fun _ => ρ) X * φ X) =
      (ball (0 : Space d) b).indicator fun X => ρ * ‖X‖ ^ 2 := by
    funext X
    by_cases hX : X ∈ ball (0 : Space d) b
    · rw [Set.indicator_of_mem hX, Set.indicator_of_mem hX, he hX]
    · rw [Set.indicator_of_notMem hX, Set.indicator_of_notMem hX, zero_mul]
  have h := integral_odometerProfile_mul_laplacian hd (mul_pos hθ hκ) hρ φ hφ hc
  have h0 : φ 0 = 0 := by simp [φ]
  rw [hs, hi, h0, sub_zero, integral_indicator measurableSet_ball,
    integral_const_mul, integral_mul_const] at h
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rw [← integral_topplings_ball hd hκ hρ, integral_div, ← mul_div_assoc,
    eq_div_iff (by positivity)]
  exact (by ring : _ = (∫ X, odometerProfile d (θ * κ) ρ X) * (θ * κ * (2 * d))).trans h

/-- Scaling of the Green function difference. The additive logarithmic
term cancels in dimension two. -/
private theorem scale_green_diff {a r b s : ℝ} (hr : 0 < r) (hb : 0 < b) (hs : 0 < s) :
    s ^ 2 * (fundamentalSolution d a (r / s) - fundamentalSolution d a b) =
      s ^ d * (fundamentalSolution d a r - fundamentalSolution d a (b * s)) := by
  by_cases hd : d = 2
  · subst d
    simp only [fundamentalSolution, ite_true, Real.log_div hr.ne' hs.ne',
      Real.log_mul hb.ne' hs.ne']
    ring
  · have hs' : s ^ (2 - (d : ℝ)) = s ^ 2 / s ^ d := by
      rw [Real.rpow_sub hs, Real.rpow_natCast, Real.rpow_two]
    simp only [fundamentalSolution, ite_eq_right hd, Real.div_rpow hr.le hs.le,
      Real.mul_rpow hb.le hs.le, hs']
    field_simp

/-- At each positive time the explicit Green function profile in (ft)
is the dilation of the unit profile. The identity is only needed away
from the origin, where the profile has a pole. -/
theorem time_profile_eq (hd : 2 ≤ d) {a ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    {X : Space d} (hX : X ≠ 0) :
    t ^ (2 / (d : ℝ)) * odometerProfile d a ρ ((t ^ (1 / (d : ℝ)))⁻¹ • X) =
      let B := ballRadius d ρ * t ^ (1 / (d : ℝ))
      if ‖X‖ < B then t * (fundamentalSolution d a ‖X‖ - fundamentalSolution d a B) +
        ρ / (2 * d * a) * (‖X‖ ^ 2 - B ^ 2) else 0 := by
  let s := t ^ (1 / (d : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have ht' : s ^ d = t := by
    unfold s
    rw [one_div]
    exact Real.rpow_inv_natCast_pow ht.le (by omega)
  have he : t ^ (2 / (d : ℝ)) = s ^ 2 := by
    unfold s
    rw [← Real.rpow_mul_natCast ht.le]
    congr 1
    push_cast
    ring
  have hn : ‖s⁻¹ • X‖ = ‖X‖ / s := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs), div_eq_inv_mul]
  change t ^ (2 / (d : ℝ)) * odometerProfile d a ρ (s⁻¹ • X) =
      if ‖X‖ < ballRadius d ρ * s then
        t * (fundamentalSolution d a ‖X‖ - fundamentalSolution d a (ballRadius d ρ * s)) +
          ρ / (2 * d * a) * (‖X‖ ^ 2 - (ballRadius d ρ * s) ^ 2) else 0
  simp only [he, odometerProfile, hn, div_lt_iff₀ hs]
  split
  · rw [mul_add, scale_green_diff (norm_pos_iff.mpr hX) (ballRadius_pos hρ) hs, ht']
    rw [← mul_assoc, mul_comm (s ^ 2), mul_assoc, mul_sub (s ^ 2), div_pow,
      mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne'), mul_pow (ballRadius d ρ)]
    ring
  · exact mul_zero _

/-- Change of variables against a spatial test. At zero time the profile
vanishes because its time prefactor is zero. -/
theorem integral_time_profile_mul (hd : 2 ≤ d) (a ρ : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (f : Space d → ℝ) :
    (∫ X, f X * (t ^ (2 / (d : ℝ)) *
      odometerProfile d a ρ ((t ^ (1 / (d : ℝ)))⁻¹ • X))) =
      t ^ (1 + 2 / (d : ℝ)) *
        ∫ X, f (t ^ (1 / (d : ℝ)) • X) * odometerProfile d a ρ X := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rcases ht.eq_or_lt with rfl | ht
  · simp [Real.zero_rpow (by positivity : 2 / (d : ℝ) ≠ 0),
      Real.zero_rpow (by positivity : 1 + 2 / (d : ℝ) ≠ 0)]
  have hs : 0 < t ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos ht _
  have he : (t ^ (1 / (d : ℝ))) ^ Module.finrank ℝ (Space d) = t := by
    rw [show Module.finrank ℝ (Space d) = d by simp [Space], one_div]
    exact Real.rpow_inv_natCast_pow ht.le (by omega)
  rw [integral_comp_smul_mul_eq (μ := volume) (f := f) (g := odometerProfile d a ρ) hs,
    he, Real.rpow_add ht, Real.rpow_one, mul_comm t, mul_assoc,
    ← mul_assoc t, mul_inv_cancel₀ ht.ne', one_mul, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun X => mul_left_comm _ _ _)

/-- The mass of the continuum odometer at time `t` in terminal spatial units. -/
theorem integral_time_profile (hd : 2 ≤ d) {θ κ ρ t : ℝ}
    (hθ : 0 < θ) (hκ : 0 < κ) (hρ : 0 < ρ) (ht : 0 ≤ t) :
    θ * (∫ X, t ^ (2 / (d : ℝ)) *
      odometerProfile d (θ * κ) ρ ((t ^ (1 / (d : ℝ)))⁻¹ • X)) =
      ballRadius d ρ ^ 2 / (2 * (d + 2) * κ) * t ^ (1 + 2 / (d : ℝ)) := by
  have h := integral_time_profile_mul hd (θ * κ) ρ ht (fun _ => 1)
  simp only [one_mul] at h
  rw [h, ← integral_odometerProfile hd hθ hκ hρ]
  ring

/-- Integrability holds at all times, including zero. -/
theorem integrable_time_profile (hd : 2 ≤ d) {a ρ t : ℝ}
    (ha : 0 < a) (hρ : 0 < ρ) (ht : 0 ≤ t) :
    Integrable fun X => t ^ (2 / (d : ℝ)) *
      odometerProfile d a ρ ((t ^ (1 / (d : ℝ)))⁻¹ • X) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  rcases ht.eq_or_lt with rfl | ht
  · simp [Real.zero_rpow (by positivity : 2 / (d : ℝ) ≠ 0)]
  have h := integral_time_profile hd zero_lt_one ha hρ ht.le
  rw [one_mul, one_mul] at h
  have hb : 0 < ballRadius d ρ := ballRadius_pos hρ
  by_contra hn
  rw [integral_undef hn] at h
  exact (ne_of_lt (by positivity : 0 < ballRadius d ρ ^ 2 /
    (2 * (d + 2) * a) * t ^ (1 + 2 / (d : ℝ)))) h

end SandpileIntegration
