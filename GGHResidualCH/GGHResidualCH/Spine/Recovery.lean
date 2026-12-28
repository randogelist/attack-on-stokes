import GGHResidualCH.Spine.Histories
import GGHResidualCH.Spine.Jet

/-! Reflection recovers the derivative in any nonzero profile direction. -/
noncomputable section
namespace GGHResidualCH
open Set RiemannWetzel
open scoped ComplexConjugate
set_option autoImplicit false

variable {W Z : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def loop (h : W) (c : ℝ) (f : Fn) (t : ℝ) : W := amp c f t • h

theorem graph_force (G : Graph W Z) (h : W) (c : ℝ) {f : Fn} (hf : Seed f) :
    G.momentum (loop h c f) = force (G.D h) (G.L h) (G.B h h) c f := by
  funext t
  have ha := (amp_analytic c hf t (mem_univ t)).differentiableAt
  unfold Graph.momentum loop force
  simp only [deriv_smul_const ha, map_smul, ContinuousLinearMap.smul_apply,
    smul_smul, pow_two]

theorem graph_realized (G : Graph W Z) (smooth : (ℝ → W) → Prop)
    (h : W) (c : ℝ) {f : Fn} (hf : Seed f) (hs : smooth (loop h c f)) :
    G.realized smooth (force (G.D h) (G.L h) (G.B h h) c f) := by
  refine ⟨loop h c f, hs, ?_, ?_, ?_, ?_, (graph_force G h c hf).symm⟩
  · intro t _
    exact (amp_analytic c hf t (mem_univ t)).smul (analyticAt_const (v := h))
  · simp [loop, amp]
  · simp [loop, amp]
  · intro t _
    simp only [loop, amp_symm c hf]

theorem bx02_reflect (h l q : Z) (c : ℝ) {f : Fn} (hf : Seed f) (t : ℝ) :
    force h l q c f t - force h l q c f (1-t) =
      (2 * deriv (amp c f) t) • h := by
  have hd : deriv (amp c f) t = -deriv (amp c f) (1-t) := by
    have e : (fun x => amp c f (1-x)) = amp c f := funext (amp_symm c hf)
    exact (congrArg (fun u : ℝ → ℝ => deriv u t) e).symm.trans
      (deriv_comp_const_sub (amp c f) 1 t)
  have he : deriv (amp c f) (1-t) = -deriv (amp c f) t := by linarith
  simp only [force, amp_symm c hf, he, neg_smul, two_mul, add_smul]
  abel

theorem bx02_even (h l q : Z) (c : ℝ) {f : Fn} (hf : Seed f) (t : ℝ) :
    force h l q c f t + force h l q c f (1-t) =
      (2 * amp c f t) • l + (2 * (amp c f t)^2) • q := by
  have v := sub_eq_iff_eq_add.mp (bx02_reflect h l q c hf t)
  have d : force h l q c f (1-t) = force h l q c f t - (2 * deriv (amp c f) t) • h := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact v.symm
  rw [d]
  simp only [force, two_mul, add_smul]
  abel

theorem bx02_readout (h l q : Z) (c : ℝ) {f : Fn} (hf : Seed f) (t : ℝ)
    (p : Z →ₗ[ℝ] ℝ) (hq : p q = 0) :
    p (force h l q c f t + force h l q c f (1-t)) =
      2 * c * (t * (1-t)) * p l * (f (t : ℂ)).re := by
  rw [bx02_even h l q c hf, map_add, map_smul, map_smul, hq]
  simp only [amp, smul_eq_mul]
  ring

theorem real_value {f : Fn} (hf : Seed f) (t : ℝ) :
    f (t : ℂ) = ((f (t : ℂ)).re : ℂ) := by
  have he : f (conj (t : ℂ)) = conj (f (t : ℂ)) := hf.symmetry.2 (t : ℂ)
  rw [Complex.conj_ofReal] at he
  exact (Complex.conj_eq_iff_re.mp he.symm).symm

theorem amp_ext {c : ℝ} (hc : 0 < c) {f g : Fn}
    (df : Differentiable ℂ f) (dg : Differentiable ℂ g)
    (fr : ∀ t : ℝ, f (t : ℂ) = ((f (t : ℂ)).re : ℂ))
    (gr : ∀ t : ℝ, g (t : ℂ) = ((g (t : ℂ)).re : ℂ))
    (ha : ∀ t : ℝ, amp c f t = amp c g t) : f = g := by
  by_contra hn
  have hcnt := coincidence_countable df dg hn
  have hreal : (Ioo (0:ℝ) 1).Countable := by
    apply countable_of_injective_of_countable_image
      (show InjOn (fun t : ℝ => (t : ℂ)) (Ioo 0 1) from Complex.ofReal_injective.injOn)
    apply hcnt.mono
    rintro _ ⟨t, ht, rfl⟩
    have hw : c * (t * (1-t)) ≠ 0 :=
      (mul_pos hc (mul_pos ht.1 (sub_pos.mpr ht.2))).ne'
    have hfg : (f (t : ℂ)).re = (g (t : ℂ)).re := mul_left_cancel₀ hw (ha t)
    change f (t : ℂ) = g (t : ℂ)
    exact (fr t).trans ((congrArg Complex.ofReal hfg).trans (gr t).symm)
  have hle := Cardinal.le_aleph0_iff_set_countable.mpr hreal
  rw [Cardinal.mk_Ioo_real (show (0:ℝ) < 1 by norm_num)] at hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge (Cardinal.aleph_one_le_continuum.trans hle)

theorem bx02_recover {h : Z} (hh : h ≠ 0) (l q : Z)
    {c : ℝ} (hc : 0 < c) {f g : Fn} (hf : Seed f) (hg : Seed g)
    (he : force h l q c f = force h l q c g) : f = g := by
  have hd (t : ℝ) : deriv (amp c f) t = deriv (amp c g) t := by
    have h₁ := bx02_reflect h l q c hf t
    rw [he, bx02_reflect h l q c hg] at h₁
    have hz : (2 * deriv (amp c g) t - 2 * deriv (amp c f) t) • h = 0 := by
      rw [sub_smul, h₁, sub_self]
    have := (smul_eq_zero.mp hz).resolve_right hh
    linarith
  have ha (t : ℝ) : amp c f t = amp c g t := by
    have df : Differentiable ℝ (amp c f) := fun x =>
      (amp_analytic c hf x (mem_univ x)).differentiableAt
    have dg : Differentiable ℝ (amp c g) := fun x =>
      (amp_analytic c hg x (mem_univ x)).differentiableAt
    have hz (x : ℝ) : deriv (fun y => amp c f y - amp c g y) x = 0 := by
      rw [deriv_fun_sub (df x) (dg x), hd, sub_self]
    have e := is_const_of_deriv_eq_zero (f := fun x => amp c f x - amp c g x) (df.sub dg) hz t 0
    simpa [Pi.sub_apply, amp, sub_eq_zero] using e
  exact amp_ext hc hf.entire hg.entire (real_value hf) (real_value hg) ha

theorem bx02_budget {h : Z} (hh : h ≠ 0) (l q : Z)
    {c : ℝ} (hc : 0 < c) {f : Fn} (hf : Seed f) :
    0 < budget (force h l q c f) := by
  let r := force h l q c f
  have hr : AnalyticOnNhd ℝ r univ := force_analytic h l q c hf
  have nz : ∃ t ∈ unitTimes, r t ≠ 0 := by
    by_contra! hz
    have he : r = (0 : ℝ → Z) := eq_of_real_interval hr
      (fun _ _ => analyticAt_const) (fun _ ht => hz _ ht)
    have hd (t : ℝ) : deriv (amp c f) t = 0 := by
      have ht := bx02_reflect h l q c hf t
      change r t - r (1-t) = _ at ht
      rw [he, Pi.zero_apply, Pi.zero_apply, sub_zero] at ht
      have := (smul_eq_zero.mp ht.symm).resolve_right hh
      linarith
    have df : Differentiable ℝ (amp c f) := fun x =>
      (amp_analytic c hf x (mem_univ x)).differentiableAt
    apply hf.nonzero
    apply amp_ext (g := 0) hc hf.entire (differentiable_const (0 : ℂ)) (real_value hf)
    · intro t
      simp
    · intro t
      have hzero := is_const_of_deriv_eq_zero df hd t 0
      rw [hzero]
      simp [amp]
  obtain ⟨t, ht, hne⟩ := nz
  have hcont : Continuous r :=
    continuous_iff_continuousAt.mpr fun x => (hr x (mem_univ x)).continuousAt
  unfold budget
  apply Real.sqrt_pos.mpr
  exact intervalIntegral.integral_pos zero_lt_one (hcont.norm.pow 2).continuousOn
    (fun _ _ => sq_nonneg _) ⟨t, ht, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩

end GGHResidualCH
end
