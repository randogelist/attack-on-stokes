import GGHResidualCH.Spine.Recovery

/-! A common scaling parameter on an uncountable subfamily.
The cost is the actual L² norm computed by the interval integral. -/
noncomputable section
namespace GGHResidualCH
open Set RiemannWetzel
set_option autoImplicit false

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem budget_bound {r : ℝ → Z} (hr : Continuous r) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ t ∈ unitTimes, ‖r t‖ ≤ M) : budget r ≤ M := by
  have hc : Continuous (fun t : ℝ => M^2) := continuous_const
  have hi := intervalIntegral.integral_mono_on (a := 0) (b := 1) (μ := MeasureTheory.volume)
    zero_le_one ((hr.norm.pow 2).intervalIntegrable 0 1) (hc.intervalIntegrable 0 1)
    (fun t ht => pow_le_pow_left₀ (norm_nonneg _) (h t ht) 2)
  unfold budget
  apply (Real.sqrt_le_iff).mpr
  exact ⟨hM, by simpa [intervalIntegral.integral_const] using hi⟩

theorem force_scale (h l q : Z) (c : ℝ) (f : Fn) (t : ℝ) :
    force h l q c f t =
      c • force h l 0 1 f t + c^2 • force (0 : Z) 0 q 1 f t := by
  have e : amp c f = fun x => c * amp 1 f x := by
    funext x
    unfold amp
    ring
  simp only [force, e, deriv_const_mul_field, smul_zero, zero_add, add_zero,
    smul_add, smul_smul, mul_pow]

private def envelope (h l q : Z) (f : Fn) (t : ℝ) : ℝ :=
  ‖force h l 0 1 f t‖ + ‖force (0 : Z) 0 q 1 f t‖

private theorem scale_bound (h l q : Z) {f : Fn} (hf : Seed f) {c : ℝ}
    (hc : 0 < c) (hc' : c ≤ 1) {M : ℝ} (hm : 0 ≤ M)
    (he : ∀ t ∈ unitTimes, envelope h l q f t ≤ M) :
    budget (force h l q c f) ≤ c*M := by
  have cont : Continuous (force h l q c f) :=
    continuous_iff_continuousAt.mpr fun t =>
      (force_analytic h l q c hf t (mem_univ t)).continuousAt
  apply budget_bound cont (mul_nonneg hc.le hm)
  intro t ht
  rw [force_scale]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (sq_nonneg c)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he t ht) hc.le)
  unfold envelope
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by nlinarith : c^2 ≤ c) (norm_nonneg _))

/-- The subfamily is chosen once. The same scale applies to every observation. -/
theorem bx06 (h l q : Z) {S : Set Fn} (hu : ¬ S.Countable)
    (hs : ∀ f ∈ S, Seed f) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ U : Set Fn, U ⊆ S ∧ ¬ U.Countable ∧
      ∀ f ∈ U, budget (force h l q c f) < ε := by
  classical
  let U : ℕ → Set Fn := fun n =>
    {f | f ∈ S ∧ ∀ t ∈ unitTimes, envelope h l q f t ≤ (n:ℝ) + 1}
  have cover : S ⊆ ⋃ n, U n := by
    intro f hf
    have hc (x y z : Z) : Continuous (force x y z 1 f) :=
      continuous_iff_continuousAt.mpr fun t =>
        (force_analytic x y z 1 (hs f hf) t (mem_univ t)).continuousAt
    have hcont : Continuous (envelope h l q f) :=
      (hc h l 0).norm.add (hc 0 0 q).norm
    have hk : IsCompact unitTimes := isCompact_Icc
    obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hcont.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt M
    apply mem_iUnion.mpr
    refine ⟨n, hf, fun t ht => ?_⟩
    have hv := hM t ht
    rw [Real.norm_eq_abs] at hv
    exact (le_abs_self _).trans (hv.trans (by linarith))
  have existsU : ∃ n, ¬ (U n).Countable := by
    by_contra! h
    exact hu ((countable_iUnion h).mono cover)
  obtain ⟨n, hn⟩ := existsU
  let M := (n:ℝ) + 1
  have hm : 0 < M := by unfold M; positivity
  let c := min 1 (ε / (2*M))
  have hc : 0 < c := lt_min one_pos (by positivity)
  have hc' : c * (2*M) ≤ ε := (le_div_iff₀ (by positivity : 0 < 2*M)).mp
    (min_le_right 1 _)
  refine ⟨c, hc, U n, fun _ hf => hf.1, hn, ?_⟩
  intro f hf
  exact lt_of_le_of_lt (scale_bound h l q (hs f hf.1) hc (min_le_left 1 _) hm.le hf.2)
    (by nlinarith)

end GGHResidualCH
end
