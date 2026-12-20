import FRONTIER_PRIME.AxisUnit.Completion

/-! Reflection preserves the zeros of the given continuation, including
their analytic multiplicities. Only agreement on the open strip is used. -/

namespace FrontierPrime.AU
open Filter TheEndOfRH
open scoped Topology
set_option autoImplicit false

private theorem strip_reflect {z : ℂ} (hz : InCriticalStrip z) :
    InCriticalStrip (1 - z) := by
  have hr : (1 - z).re = 1 - z.re := by rw [Complex.sub_re, Complex.one_re]
  exact ⟨by linarith only [hr, hz.2], by linarith only [hr, hz.1]⟩

private theorem gamma_regular {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ Complex.Gamma z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have ho : IsOpen {w : ℂ | 0 < w.re} :=
    (isOpen_Ioi : IsOpen (Set.Ioi (0 : ℝ))).preimage Complex.continuous_re
  filter_upwards [ho.mem_nhds hz] with w hw
  change 0 < w.re at hw
  apply Complex.differentiableAt_Gamma
  intro k hk
  rw [hk, Complex.neg_re, Complex.natCast_re] at hw
  exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg k))) hw

private noncomputable def stripFactor (r c : ℕ) (a z : ℂ) : ℂ :=
  z * (z - 1) * Complex.exp (z * a) * Complex.Gamma (z / 2) ^ r * Complex.Gamma z ^ c

private theorem strip_factor_regular (r c : ℕ) (a : ℂ) {z : ℂ} (hz : InCriticalStrip z) :
    AnalyticAt ℂ (stripFactor r c a) z ∧ stripFactor r c a z ≠ 0 := by
  have hh : 0 < (z / 2).re := by
    rw [Complex.div_ofNat_re]
    exact div_pos hz.1 (by norm_num)
  have h0 : z ≠ 0 := by
    intro he
    have h := hz.1
    rw [he, Complex.zero_re] at h
    exact lt_irrefl _ h
  have h1 : z - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have h := hz.2
    rw [he, Complex.one_re] at h
    exact lt_irrefl _ h
  have hp : AnalyticAt ℂ (fun w : ℂ => w * (w - 1) * Complex.exp (w * a)) z :=
    (show Differentiable ℂ (fun w : ℂ => w * (w - 1) * Complex.exp (w * a)) by
      fun_prop).analyticAt z
  have hhalf : AnalyticAt ℂ (fun w : ℂ => w / 2) z :=
    (show Differentiable ℂ (fun w : ℂ => w / 2) by fun_prop).analyticAt z
  have hg : AnalyticAt ℂ (fun w : ℂ => Complex.Gamma (w / 2)) z :=
    (gamma_regular hh).comp (f := fun w : ℂ => w / 2) hhalf
  refine ⟨((hp.mul (hg.pow r)).mul ((gamma_regular hz.1).pow c)), ?_⟩
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero h0 h1) (Complex.exp_ne_zero _))
    (pow_ne_zero r (Complex.Gamma_ne_zero_of_re_pos hh)))
    (pow_ne_zero c (Complex.Gamma_ne_zero_of_re_pos hz.1))

private theorem completion_on_strip {Q Z : ℂ → ℂ} {r c : ℕ} {δ : ℝ}
    (hd : Differentiable ℂ Q)
    (hc : ∀ z, InCriticalStrip z → Q z = completed r c δ Z z)
    (z : ℂ) (hz : InCriticalStrip z) :
    (Q z = 0 ↔ Z z = 0) ∧ analyticOrderAt Z z = analyticOrderAt Q z := by
  let a := (δ : ℂ) / 2 - (r : ℂ) / 2 * (Real.log Real.pi : ℂ) -
    (c : ℂ) * (Real.log (2 * Real.pi) : ℂ)
  let W := stripFactor r c a
  have he (w : ℂ) (hw : InCriticalStrip w) : Q w = W w * Z w := hc w hw
  have hw : AnalyticAt ℂ W z ∧ W z ≠ 0 := strip_factor_regular r c a hz
  constructor
  · rw [he z hz, mul_eq_zero, or_iff_right hw.2]
  · have ho : IsOpen {w : ℂ | InCriticalStrip w} :=
      (isOpen_Ioo : IsOpen (Set.Ioo (0 : ℝ) 1)).preimage Complex.continuous_re
    have heq : Z =ᶠ[𝓝 z] Q * W⁻¹ := by
      filter_upwards [ho.mem_nhds hz] with w h
      change InCriticalStrip w at h
      have hn : W w ≠ 0 := (strip_factor_regular r c a h).2
      change Z w = Q w * (W w)⁻¹
      rw [he w h, mul_comm (W w), mul_assoc, mul_inv_cancel₀ hn, mul_one]
    have hi : analyticOrderAt W⁻¹ z = 0 :=
      analyticOrderAt_eq_zero.mpr (Or.inr (inv_ne_zero hw.2))
    rw [analyticOrderAt_congr heq, analyticOrderAt_mul (hd.analyticAt z) (hw.1.inv hw.2),
      hi, add_zero]

private theorem reflected_order {Q : ℂ → ℂ} (hs : ∀ w, Q (1 - w) = Q w) (z : ℂ) :
    analyticOrderAt Q z = analyticOrderAt Q (1 - z) := by
  have ha : AnalyticAt ℂ (fun w : ℂ => 1 - w) z :=
    (show Differentiable ℂ (fun w : ℂ => 1 - w) by fun_prop).analyticAt z
  have hd : deriv (fun w : ℂ => 1 - w) z ≠ 0 := by
    rw [((hasDerivAt_id' z).const_sub (1 : ℂ)).deriv]
    norm_num
  have he : Q ∘ (fun w : ℂ => 1 - w) = Q := funext hs
  have h := analyticOrderAt_comp_of_deriv_ne_zero (f := Q) ha hd
  rw [he] at h
  exact h

theorem reflected_zeros {m n : ℕ} {F : DedekindContinuation (ES.KField m n)}
    {Q : ℂ → ℂ} (hd : Differentiable ℂ Q) (hs : ∀ z, Q (1 - z) = Q z)
    (hc : ∀ z, InCriticalStrip z →
      Q z = completed (UC.rCount m n) (UC.cCount m n) (ES.logDiscK m n) F.value z) :
    ∃ τ : UC.ZeroIndex F ≃ UC.ZeroIndex F, ∀ i, UC.zeroValue F (τ i) = 1 - UC.zeroValue F i := by
  let Z := {z : ℂ // InCriticalStrip z ∧ F.value z = 0}
  have hz (z : Z) : F.value (1 - z.val) = 0 := by
    apply (completion_on_strip hd hc _ (strip_reflect z.property.1)).1.mp
    rw [hs]
    exact (completion_on_strip hd hc _ z.property.1).1.mpr z.property.2
  let f : Z → Z := fun z => ⟨1 - z.val, strip_reflect z.property.1, hz z⟩
  have hinv : Function.Involutive f := by
    intro z
    apply Subtype.ext
    change 1 - (1 - z.val) = z.val
    ring
  let e : Z ≃ Z := ⟨f, f, hinv, hinv⟩
  have hm (z : Z) : analyticOrderNatAt F.value z.val = analyticOrderNatAt F.value (e z).val := by
    change analyticOrderNatAt F.value z.val = analyticOrderNatAt F.value (1 - z.val)
    unfold analyticOrderNatAt
    rw [(completion_on_strip hd hc _ z.property.1).2,
      (completion_on_strip hd hc _ (strip_reflect z.property.1)).2, reflected_order hs z.val]
  let B : Z → Type := fun z => Fin (analyticOrderNatAt F.value z.val)
  refine ⟨Equiv.sigmaCongr (β₁ := B) (β₂ := B) e (fun z => finCongr (hm z)), ?_⟩
  intro i
  rfl

end FrontierPrime.AU
