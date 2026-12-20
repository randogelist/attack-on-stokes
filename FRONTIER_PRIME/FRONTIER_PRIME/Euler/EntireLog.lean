import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Equal analytic orders allow division across every common zero.
An entire primitive of the resulting logarithmic derivative then gives
an entire logarithm, up to a single additive constant. -/

namespace FrontierPrime.Expanded
open Filter
open scoped Topology
set_option autoImplicit false

private theorem finite_order_at {H : ℂ → ℂ} (hd : Differentiable ℂ H)
    (h0 : H 0 ≠ 0) (z : ℂ) : analyticOrderAt H z ≠ ⊤ := by
  intro ht
  have he : H = 0 :=
    (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hd.analyticAt).mp ht
  exact h0 (congrFun he 0)

/-- At a zero of order n, the local analytic representative of Q/P is
the quotient of the nonvanishing factors left after cancelling (w-z)^n. -/
private theorem regular_quotient {Q P : ℂ → ℂ}
    (hQ : Differentiable ℂ Q) (hP : Differentiable ℂ P)
    (hQ0 : Q 0 ≠ 0) (hP0 : P 0 ≠ 0)
    (he : ∀ z, analyticOrderAt Q z = analyticOrderAt P z) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, H z ≠ 0) ∧ ∀ z, Q z = H z * P z := by
  let H := toMeromorphicNFOn (Q / P) Set.univ
  have hm : MeromorphicOn (Q / P) Set.univ :=
    fun z _ => (hQ.analyticAt z).meromorphicAt.div (hP.analyticAt z).meromorphicAt
  have hnf : MeromorphicNFOn H Set.univ :=
    meromorphicNFOn_toMeromorphicNFOn (Q / P) Set.univ
  have local_result (z : ℂ) : AnalyticAt ℂ H z ∧ H z ≠ 0 ∧ Q z = H z * P z := by
    obtain ⟨q, hq, hq0, hqe⟩ :=
      (hQ.analyticAt z).analyticOrderAt_ne_top.mp (finite_order_at hQ hQ0 z)
    obtain ⟨p, hp, hp0, hpe⟩ :=
      (hP.analyticAt z).analyticOrderAt_ne_top.mp (finite_order_at hP hP0 z)
    have hn : analyticOrderNatAt Q z = analyticOrderNatAt P z := by
      simp only [analyticOrderNatAt, he z]
    have hqf : ∀ᶠ w in 𝓝 z, Q w = (w - z) ^ analyticOrderNatAt P z * q w := by
      simpa only [EventuallyEq, smul_eq_mul, hn] using hqe
    have hpf : ∀ᶠ w in 𝓝 z, P w = (w - z) ^ analyticOrderNatAt P z * p w := by
      simpa only [EventuallyEq, smul_eq_mul] using hpe
    have ha : AnalyticAt ℂ (q / p) z := hq.div hp hp0
    have hcancel : Q / P =ᶠ[𝓝[≠] z] q / p := by
      rw [EventuallyEq, eventually_nhdsWithin_iff]
      filter_upwards [hqf, hpf] with w hqw hpw hw
      have hw' : w ≠ z := hw
      change Q w / P w = q w / p w
      rw [hqw, hpw, mul_div_mul_left _ _ (pow_ne_zero _ (sub_ne_zero.mpr hw'))]
    have hlocal : H =ᶠ[𝓝 z] q / p :=
      ((hnf (Set.mem_univ z)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
        ha.meromorphicNFAt).mp
        ((hm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z)).trans hcancel)
    refine ⟨ha.congr hlocal.symm, ?_, ?_⟩
    · rw [hlocal.eq_of_nhds, Pi.div_apply]
      exact div_ne_zero hq0 hp0
    · rw [hlocal.eq_of_nhds, Pi.div_apply, hqf.self_of_nhds, hpf.self_of_nhds,
        mul_left_comm (q z / p z), div_mul_cancel₀ _ hp0]
  exact ⟨H, fun z => (local_result z).1.differentiableAt,
    fun z => (local_result z).2.1, fun z => (local_result z).2.2⟩

private theorem log_of_entire_unit {H : ℂ → ℂ} (hd : Differentiable ℂ H)
    (hne : ∀ z, H z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, H z = Complex.exp (g z) := by
  have hl : Differentiable ℂ (logDeriv H) := by
    rw [logDeriv, div_eq_mul_inv]
    exact hd.deriv.mul (hd.inv hne)
  obtain ⟨G, hG⟩ := hl.isExactOn_univ
  have hdG : Differentiable ℂ G := fun z => (hG z (Set.mem_univ z)).differentiableAt
  have he : Set.EqOn (logDeriv H) (logDeriv (fun z => Complex.exp (G z))) Set.univ := by
    intro z hz
    rw [logDeriv_apply (fun x => Complex.exp (G x)), (hG z hz).cexp.deriv,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  obtain ⟨c, hc, hscale⟩ :=
    (logDeriv_eqOn_iff hd.differentiableOn hdG.cexp.differentiableOn
      isOpen_univ isPreconnected_univ (fun _ _ => Complex.exp_ne_zero _)
      (fun z _ => hne z)).mp he
  refine ⟨fun z => Complex.log c + G z, hdG.const_add _, ?_⟩
  intro z
  rw [Complex.exp_add, Complex.exp_log hc]
  exact hscale (Set.mem_univ z)

theorem entire_log_of_order_eq {Q P : ℂ → ℂ}
    (hQ : Differentiable ℂ Q) (hP : Differentiable ℂ P)
    (hQ0 : Q 0 ≠ 0) (hP0 : P 0 ≠ 0)
    (he : ∀ z, analyticOrderAt Q z = analyticOrderAt P z) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, Q z = Complex.exp (g z) * P z := by
  obtain ⟨H, hd, hn, hmul⟩ := regular_quotient hQ hP hQ0 hP0 he
  obtain ⟨g, hg, hex⟩ := log_of_entire_unit hd hn
  exact ⟨g, hg, fun z => by rw [hmul z, hex z]⟩

end FrontierPrime.Expanded
