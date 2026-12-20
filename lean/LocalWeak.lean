import GrainLimit
import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Identification of the limit measure

The bounded continuous test integrals determine a finite measure. The
density is constant on the limiting ball and zero outside it.
-/

open Filter Topology MeasureTheory SandpileBall BoundedContinuousFunction

namespace SandpileIntegration

/-- Volume on the limiting ball, multiplied by the bulk density. -/
noncomputable def localLaw {d : ℕ} (ρ : ℝ) : Measure (Space d) :=
  ENNReal.ofReal ρ • volume.restrict (Metric.ball (0 : Space d) (ballRadius d ρ))

/-- The weak test identity characterizes the local law. -/
theorem localLaw_unique {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (μ : Measure (Space d)) [IsFiniteMeasure μ]
    (hμ : ∀ φ : Space d →ᵇ ℝ, (∫ x, φ x ∂μ) =
      ρ * ∫ X in Metric.ball 0 (ballRadius d ρ), φ X) :
    μ = localLaw (d := d) ρ := by
  unfold localLaw
  have : IsFiniteMeasure (ENNReal.ofReal ρ •
      volume.restrict (Metric.ball (0 : Space d) (ballRadius d ρ))) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [hμ φ, integral_smul_measure, ENNReal.toReal_ofReal hρ.le, smul_eq_mul]

/-- The local law has constant density on the open ball. -/
theorem localLaw_density {d : ℕ} (ρ : ℝ) :
    localLaw (d := d) ρ =
      volume.withDensity (fun x => ENNReal.ofReal
        ((Metric.ball (0 : Space d) (ballRadius d ρ)).indicator (fun _ => ρ) x)) := by
  let B := Metric.ball (0 : Space d) (ballRadius d ρ)
  have he : (fun x => ENNReal.ofReal (B.indicator (fun _ => ρ) x)) =
      B.indicator (fun _ => ENNReal.ofReal ρ) := by
    funext x
    by_cases h : x ∈ B <;> simp [h]
  rw [he, withDensity_indicator measurableSet_ball, withDensity_const]
  rfl

/-- The mass assigned to a box is the density times the volume of its
intersection with the limiting ball. -/
theorem localLaw_real {d : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (a b : Fin d → ℝ) :
    (localLaw (d := d) ρ).real (axisBox a b) =
      ρ * volume.real (axisBox a b ∩ Metric.ball (0 : Space d) (ballRadius d ρ)) := by
  rw [localLaw, measureReal_def, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hρ.le, Measure.restrict_apply' measurableSet_ball, measureReal_def]

end SandpileIntegration
