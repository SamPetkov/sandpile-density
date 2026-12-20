import MovingLimit

/-!
For a positive fraction of the additions the radius is bounded away from
zero. A single time mesh then works for all sites in a fixed scaled ball.
-/

open SandpileBall Filter Topology BoundedContinuousFunction

namespace SandpileIntegration

/-- A spatial test at a fixed time in units of the radius at that time. -/
noncomputable def record_slice {d : ℕ} (F : ℝ × Space d →ᵇ ℝ) (b v : ℝ) :
    Space d →ᵇ ℝ :=
  F.compContinuous ⟨fun x => (v, (b * v ^ (1 / (d : ℝ)))⁻¹ • x), by fun_prop⟩

theorem record_slice_apply {d : ℕ} (F : ℝ × Space d →ᵇ ℝ) (b v : ℝ) (x : Space d) :
    record_slice F b v x = F (v, (b * v ^ (1 / (d : ℝ)))⁻¹ • x) := rfl

theorem norm_record_slice_le {d : ℕ} (F : ℝ × Space d →ᵇ ℝ) (b v : ℝ) :
    ‖record_slice F b v‖ ≤ ‖F‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg F)).2
  intro x
  rw [record_slice_apply]
  exact F.norm_coe_le_norm _

/-- Freeze time uniformly on a compact window separated from zero. -/
theorem uniform_record_slice {d : ℕ} (F : ℝ × Space d →ᵇ ℝ)
    {δ b K ε : ℝ} (hδ : 0 < δ) (hb : 0 < b) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Set.Icc δ 1, ∀ v ∈ Set.Icc δ 1, |v-t| < η →
      ∀ x : Space d, ‖x‖ ≤ K → |record_slice F b t x - record_slice F b v x| < ε := by
  let S := Set.Icc δ 1 ×ˢ Metric.closedBall (0 : Space d) K
  have hc : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have ht : ContinuousOn (fun p : ℝ × Space d => p.1) S := continuous_fst.continuousOn
  have hp (p : ℝ × Space d) (h : p ∈ S) : 0 < p.1 := hδ.trans_le h.1.1
  have hr : ContinuousOn (fun p : ℝ × Space d => b * p.1 ^ (1 / (d : ℝ))) S :=
    continuousOn_const.mul (ht.rpow_const (fun p h => Or.inl (hp p h).ne'))
  have hinv := hr.inv₀ (fun p h => (mul_pos hb (Real.rpow_pos_of_pos (hp p h) _)).ne')
  have hf : ContinuousOn (fun p : ℝ × Space d => record_slice F b p.1 p.2) S :=
    F.continuous.comp_continuousOn (ht.prodMk (hinv.smul continuous_snd.continuousOn))
  obtain ⟨η, hη, hu⟩ :=
    Metric.uniformContinuousOn_iff.mp (hc.uniformContinuousOn_of_continuous hf) ε hε
  refine ⟨η, hη, ?_⟩
  intro t ht' v hv hvt x hx
  have hx' : x ∈ Metric.closedBall (0 : Space d) K := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  have hdist : dist (t, x) (v, x) < η := by
    rw [Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, abs_sub_comm]
    exact ⟨hvt, hη⟩
  rw [← Real.dist_eq]
  exact hu (t, x) ⟨ht', hx'⟩ (v, x) ⟨hv, hx'⟩ hdist

/-- Convergence from an arbitrary family of approximations. The
approximating sequence and its limit can both depend on the tolerance. -/
theorem tendsto_record_approx {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ (g : ℕ → ℝ) (b : ℝ), Tendsto g atTop (𝓝 b) ∧
      (∀ᶠ n in atTop, |f n - g n| ≤ ε) ∧ |a - b| ≤ ε) :
    Tendsto f atTop (𝓝 a) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have h0 : 0 < ε / 3 := by positivity
  obtain ⟨g, b, hg, hf, ha⟩ := h _ h0
  filter_upwards [hf, (Metric.tendsto_nhds.mp hg _ h0)] with n hn hng
  have ht := dist_triangle (f n) (g n) a
  have hg' := dist_triangle (g n) b a
  rw [dist_comm b a] at hg'
  rw [← Real.dist_eq] at hn ha
  linarith

/-- The nonnegative error can be taken to be an upper bound uniform over
the permitted sources and histories. The boundedness assumption makes the
real-valued limsup meaningful. -/
theorem uniform_record_limsup {ι : Type*} {f : ℕ → ι → ℝ} {a : ι → ℝ} {e : ℕ → ℝ}
    (hb : IsBoundedUnder (· ≤ ·) atTop e)
    (he : ∀ᶠ n in atTop, ∀ i, |f n i - a i| ≤ e n)
    (h : ∀ ε : ℝ, 0 < ε → limsup e atTop ≤ 2 * ε) :
    TendstoUniformly f a atTop := by
  refine Metric.tendstoUniformly_iff.mpr ?_
  intro ε hε
  have hlt : limsup e atTop < ε := (h (ε / 3) (by positivity)).trans_lt (by linarith)
  filter_upwards [he, eventually_lt_of_limsup_lt hlt hb] with n hn hn'
  intro i
  rw [Real.dist_eq, abs_sub_comm]
  exact (hn i).trans_lt hn'

end SandpileIntegration
