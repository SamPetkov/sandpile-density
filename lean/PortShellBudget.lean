/- Lean 4.35.0-rc2 port of Sandpile.ShellBudget from the Lean 4.31.0 project.
   The local imports use the Port prefix. The namespace is unchanged. -/
import PortClusterDegree
import PortShellTranslation

/-!
# Missing bonds in a finite lattice set

For each signed coordinate direction, take an extreme site in that
direction. A step from this site leaves the set. Counting these missing
bond ends gives a lower bound of `2 * d` even if one site is extreme in
several directions.
-/

namespace Sandpile.Density.Shell

open scoped Classical

variable {d : ℕ}

private def directedStep (x : Vertex d) (a : Fin d × Bool) : Vertex d :=
  Function.update x a.1 (x a.1 + if a.2 then 1 else -1)

private theorem degree_le_directions (A : Finset (Vertex d)) (x : Vertex d) :
    (A.filter (neighbor x)).card ≤
      (Finset.univ.filter (fun a => directedStep x a ∈ A)).card := by
  refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (f := directedStep x))
  intro y hy
  obtain ⟨hyA, i, hi, hrest⟩ := Finset.mem_filter.mp hy
  have he : directedStep x (i, decide (x i < y i)) = y := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [directedStep, Function.update_self, decide_eq_true_eq]
      split <;> omega
    · simpa only [directedStep, Function.update_of_ne hj] using hrest j hj
  exact Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hyA⟩, he⟩

private theorem missing_step {A : Finset (Vertex d)} (hA : A.Nonempty)
    (a : Fin d × Bool) : (A.filter (fun x => directedStep x a ∈ A)).card + 1 ≤ A.card := by
  apply Nat.succ_le_of_lt
  apply Finset.card_lt_card
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro h
  have closed (x) (hx : x ∈ A) := (Finset.mem_filter.mp (h hx)).2
  obtain ⟨i, b⟩ := a
  cases b with
  | false =>
    obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image A (fun y => y i) hA
    have h := hmin _ (closed x hx)
    simp [directedStep] at h
  | true =>
    obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image A (fun y => y i) hA
    have h := hmax _ (closed x hx)
    simp [directedStep] at h

/-- Each lattice site has at most two neighbours along each coordinate axis. -/
theorem lattice_degree_le (A : Finset (Vertex d)) (x : Vertex d) :
    (A.filter (neighbor x)).card ≤ 2 * d := by
  refine (degree_le_directions A x).trans ((Finset.card_filter_le _ _).trans_eq ?_)
  simp [Nat.mul_comm]

/-- Every nonempty finite lattice set has at least two missing bond ends per axis. -/
theorem lattice_degree_sum_le {A : Finset (Vertex d)} (hA : A.Nonempty) :
    (∑ x ∈ A, (A.filter (neighbor x)).card) + 2 * d ≤ 2 * d * A.card := by
  have hsum : (∑ x ∈ A, (A.filter (neighbor x)).card) ≤
      ∑ a : Fin d × Bool, (A.filter (fun x => directedStep x a ∈ A)).card := by
    refine (Finset.sum_le_sum (fun x _ => degree_le_directions A x)).trans_eq ?_
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  have hdirs := Finset.sum_le_sum
    (s := Finset.univ) (fun a _ => missing_step hA a)
  rw [Finset.sum_add_distrib] at hdirs
  have hcard : (Finset.univ : Finset (Fin d × Bool)).card = 2 * d := by
    simp [Nat.mul_comm]
  simp only [Finset.sum_const, hcard, smul_eq_mul, mul_one] at hdirs
  exact (add_le_add hsum le_rfl).trans hdirs

/-- The nonroots `S` must cover an excess of `L` grains if the attachment
is lost. Its internal bonds are counted together with the root. -/
def lossShape (r : Vertex d) (S : Finset (Vertex d)) (L : ℕ) : Prop :=
  r ∉ S ∧ L ≤ 2 ∧ (internal r S).ncard + L ≤ 2 * S.card

theorem lossShape_translate (t r : Vertex d) (S : Finset (Vertex d)) (L : ℕ) :
    lossShape (r + t) (S.image (fun z => z + t)) L ↔ lossShape r S L := by
  have inj : Function.Injective (fun z : Vertex d => z + t) := fun _ _ h => add_right_cancel h
  rw [lossShape, lossShape, internal_ncard_translate, Finset.card_image_of_injective _ inj]
  simp

variable {a b : Fin d} {r : Vertex d}

theorem sq_lossShape (hab : a ≠ b) (hr : r ∈ sq a b) :
    lossShape r ((sq a b).erase r) 0 := by
  refine ⟨Finset.notMem_erase _ _, by decide, ?_⟩
  rw [sq_internal hab hr, Finset.card_erase_of_mem hr, sq_card hab]
  decide

theorem ext_lossShape (hab : a ≠ b) (j : Fin (2*d-2)) (hr : r ∈ sq a b) :
    lossShape r ((insert (sqLeaf a b j (sqOpp a b r)) (sq a b)).erase r) 1 := by
  refine ⟨Finset.notMem_erase _ _, by decide, ?_⟩
  rw [ext_internal hab j hr, Finset.card_erase_of_mem (Finset.mem_insert_of_mem hr),
    ext_card hab j hr]
  decide

theorem lad_lossShape (hab : a ≠ b) (hr : r ∈ lad a b) {L : ℕ} (hL : L ≤ 2) :
    lossShape r ((lad a b).erase r) L := by
  refine ⟨Finset.notMem_erase _ _, hL, ?_⟩
  rw [lad_internal hab hr, Finset.card_erase_of_mem hr, lad_card hab]
  omega

end Sandpile.Density.Shell
