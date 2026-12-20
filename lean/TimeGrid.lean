import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Ring

/-! # A common partition of the time intervals in the toppling record

Use right-closed cells so that the time at a grid point belongs to the cell
ending there. The initial interval up to and including δ is treated separately. -/

namespace SandpileIntegration

theorem exists_time_grid {δ η : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) (hη : 0 < η) :
    ∃ N : ℕ, ∃ t : ℕ → ℝ, t 0 = δ ∧ t N = 1 ∧ StrictMono t ∧
      ∀ i < N, t (i+1) - t i < η := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
  have hn := (div_pos one_pos hη).trans hN
  let a := (1 - δ) / N
  have ha : 0 < a := div_pos (sub_pos.mpr hδ1) hn
  have hm : a < η := by
    refine (div_lt_iff₀ hn).mpr ?_
    rw [mul_comm]
    exact (sub_lt_self 1 hδ).trans ((div_lt_iff₀ hη).mp hN)
  refine ⟨N, fun i ↦ δ + i * a, by simp, ?_, ?_, ?_⟩
  · dsimp [a]
    rw [mul_div_cancel₀ _ hn.ne']
    ring
  · intro i j hij
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) ha) _
  · intro i _
    push_cast
    rw [show δ + ((i : ℝ) + 1) * a - (δ + (i : ℝ) * a) = a by ring]
    exact hm

private theorem grid_cell_eq {i j : ℕ} {t : ℕ → ℝ} {τ : ℝ} (ht : StrictMono t)
    (hi : τ ∈ Set.Ioc (t i) (t (i+1))) (hj : τ ∈ Set.Ioc (t j) (t (j+1))) :
    i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hj.1.not_ge (hi.2.trans (ht.monotone hij))).elim
  · exact hij
  · exact (hi.1.not_ge (hj.2.trans (ht.monotone hij))).elim

theorem time_grid_unique {N : ℕ} {t : ℕ → ℝ} {δ τ : ℝ} (h0 : t 0 = δ) (hN : t N = 1)
    (ht : StrictMono t) (hτ : τ ∈ Set.Ioc δ 1) :
    ∃! i, i ∈ Finset.range N ∧ τ ∈ Set.Ioc (t i) (t (i+1)) := by
  have ex : ∃ n, τ ≤ t n := ⟨N, by rw [hN]; exact hτ.2⟩
  have hpos : 0 < Nat.find ex := by
    apply Nat.pos_of_ne_zero
    intro he
    have H := Nat.find_spec ex
    rw [he, h0] at H
    exact hτ.1.not_ge H
  have hn : Nat.find ex ≤ N := Nat.find_min' ex (by rw [hN]; exact hτ.2)
  let i := Nat.find ex - 1
  have hl : i < Nat.find ex := Nat.sub_lt hpos one_pos
  have hi : τ ∈ Set.Ioc (t i) (t (i+1)) :=
    ⟨lt_of_not_ge (Nat.find_min ex hl), by
      rw [show i+1 = Nat.find ex from Nat.sub_add_cancel hpos]
      exact Nat.find_spec ex⟩
  exact ⟨i, ⟨Finset.mem_range.mpr (hl.trans_le hn), hi⟩, fun j hj ↦ grid_cell_eq ht hj.2 hi⟩

theorem time_grid_sum_of_mem {E : Type*} [AddCommMonoid E] {N i : ℕ} {t : ℕ → ℝ} {τ : ℝ}
    (ht : StrictMono t) (hi : i ∈ Finset.range N) (hτ : τ ∈ Set.Ioc (t i) (t (i+1)))
    (F : ℕ → E) :
    (∑ j ∈ Finset.range N, if τ ∈ Set.Ioc (t j) (t (j+1)) then F j else 0) = F i := by
  rw [Finset.sum_eq_single_of_mem i hi, ite_eq_left hτ]
  exact fun j _ hji ↦ ite_eq_right (fun hj ↦ hji (grid_cell_eq ht hj hτ))

theorem time_grid_sum_of_le {E : Type*} [AddCommMonoid E] (N : ℕ) {t : ℕ → ℝ} {δ τ : ℝ}
    (h0 : t 0 = δ) (ht : StrictMono t) (hτ : τ ≤ δ) (F : ℕ → E) :
    (∑ j ∈ Finset.range N, if τ ∈ Set.Ioc (t j) (t (j+1)) then F j else 0) = 0 := by
  refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right ?_
  exact fun hj ↦ hj.1.not_ge (hτ.trans (h0 ▸ ht.monotone (Nat.zero_le j)))

end SandpileIntegration
