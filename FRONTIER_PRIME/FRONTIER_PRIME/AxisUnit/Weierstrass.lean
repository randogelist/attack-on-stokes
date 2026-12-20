import FRONTIER_PRIME.AxisUnit.Defs

/-! Logarithmic differentiation of locally uniform products.
The finite products are eventually nonzero at the chosen point since
their limit is nonzero there. Only those products need to be differentiated
by the logarithmic product rule. -/

namespace FrontierPrime.AU
open Filter
open scoped Topology
set_option autoImplicit false

variable {ι : Type*} {U : Set ℂ} {x : ℂ} {f : ι → ℂ → ℂ} {a g : ℂ → ℂ}

/-- A fixed holomorphic prefactor contributes its own logarithmic derivative. -/
theorem hasSum_logDeriv_mul_prod (hU : IsOpen U) (hx : x ∈ U)
    (ha : DifferentiableOn ℂ a U) (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hlim : TendstoLocallyUniformlyOn
      (fun S : Finset ι => fun z => a z * ∏ i ∈ S, f i z) g atTop U)
    (hg : g x ≠ 0) :
    HasSum (fun i => logDeriv (f i) x) (logDeriv g x - logDeriv a x) := by
  have hd (S : Finset ι) :
      DifferentiableOn ℂ (fun z => a z * ∏ i ∈ S, f i z) U :=
    ha.mul (DifferentiableOn.fun_finsetProd (u := S) (f := f) fun i _ => hf i)
  have ht := Complex.logDeriv_tendsto hU hx hlim (Eventually.of_forall hd) hg
  have hsub : Tendsto (fun S : Finset ι =>
      logDeriv (fun z => a z * ∏ i ∈ S, f i z) x - logDeriv a x)
      atTop (𝓝 (logDeriv g x - logDeriv a x)) :=
    ht.sub tendsto_const_nhds
  rw [HasSum]
  refine hsub.congr' ?_
  refine ((hlim.tendsto_at hx).eventually_ne hg).mono ?_
  intro S hS
  have hn : a x ≠ 0 ∧ (∏ i ∈ S, f i x) ≠ 0 := mul_ne_zero_iff.mp hS
  have hne : ∀ i ∈ S, f i x ≠ 0 := Finset.prod_ne_zero_iff.mp hn.2
  have hdx : ∀ i ∈ S, DifferentiableAt ℂ (f i) x :=
    fun i _ => (hf i).differentiableAt (hU.mem_nhds hx)
  have hdprod : DifferentiableAt ℂ (fun z => ∏ i ∈ S, f i z) x :=
    DifferentiableAt.fun_finsetProd hdx
  change logDeriv (fun z => a z * ∏ i ∈ S, f i z) x - logDeriv a x =
    ∑ i ∈ S, logDeriv (f i) x
  rw [logDeriv_mul (f := a) (g := fun z => ∏ i ∈ S, f i z) x hn.1 hn.2
    (ha.differentiableAt (hU.mem_nhds hx)) hdprod,
    logDeriv_prod (f := f) hne hdx, add_sub_cancel_left]

/-- The finite products range over all finite subsets of the index type. -/
theorem hasSum_logDeriv_prod (hU : IsOpen U) (hx : x ∈ U)
    (hf : ∀ i, DifferentiableOn ℂ (f i) U)
    (hlim : TendstoLocallyUniformlyOn
      (fun S : Finset ι => fun z => ∏ i ∈ S, f i z) g atTop U)
    (hg : g x ≠ 0) :
    HasSum (fun i => logDeriv (f i) x) (logDeriv g x) := by
  have h := hasSum_logDeriv_mul_prod (a := fun _ => 1) (g := g) hU hx
    (by fun_prop) hf (by simpa only [one_mul] using hlim) hg
  simpa only [logDeriv_const, Pi.zero_apply, sub_zero] using h

end FrontierPrime.AU
