import FRONTIER_PRIME.AxisUnit.Products
import FRONTIER_PRIME.AxisUnit.Symmetric

/-! Differentiate the two products at the positive even integers.
Subtracting the reflected sum cancels the exponential prefactor
and the regularization in every genus-one factor. -/

namespace FrontierPrime.AU
open Filter TheEndOfRH UC
open scoped Topology
set_option autoImplicit false

variable {m n : ℕ} {F : DedekindContinuation (ES.KField m n)}

private theorem genus_at {Q : ℂ → ℂ} {A B : ℂ}
    (hlim : TendstoLocallyUniformlyOn
      (fun S : Finset (ZeroIndex F) => fun z =>
        exponential A B z * ∏ i ∈ S, genusFactor (zeroValue F i) z)
      Q atTop Set.univ) :
    Differentiable ℂ Q ∧
    ∀ z, Q z ≠ 0 → HasSum (fun i : ZeroIndex F => logDeriv (genusFactor (zeroValue F i)) z)
      (logDeriv Q z - B) := by
  have ha : DifferentiableOn ℂ (exponential A B) Set.univ :=
    (show Differentiable ℂ (exponential A B) from
      fun z => (exponential_deriv A B z).1).differentiableOn
  have hf (i : ZeroIndex F) : DifferentiableOn ℂ (genusFactor (zeroValue F i)) Set.univ :=
    (genus_diff _).differentiableOn
  constructor
  · apply differentiableOn_univ.mp
    refine hlim.differentiableOn (Eventually.of_forall fun S => ?_) isOpen_univ
    exact ha.mul (DifferentiableOn.fun_finsetProd (u := S)
      (f := fun i => genusFactor (zeroValue F i)) fun i _ => hf i)
  · intro z hz
    have h := hasSum_logDeriv_mul_prod isOpen_univ (Set.mem_univ z) ha hf hlim hz
    rw [(exponential_deriv A B z).2] at h
    exact h

private theorem genus_difference {x ρ : ℂ} (hx : 1 < x.re) (hρ : InCriticalStrip ρ) :
    (x - ρ)⁻¹ - (1 - x - ρ)⁻¹ =
      logDeriv (genusFactor ρ) x - logDeriv (genusFactor ρ) (1 - x) := by
  have hn : ρ ≠ 0 := by
    intro he
    have h := hρ.1
    rw [he, Complex.zero_re] at h
    exact lt_irrefl _ h
  have h₁ : x ≠ ρ := by
    intro he
    rw [he] at hx
    exact hx.not_ge hρ.2.le
  have h₂ : 1 - x ≠ ρ := by
    intro he
    have hi := congrArg Complex.re he
    rw [Complex.sub_re, Complex.one_re] at hi
    linarith only [hx, hi, hρ.1]
  rw [(genus_deriv hn h₁).2, (genus_deriv hn h₂).2]
  ring

theorem poisson_at {j : ℕ} (hj : 1 ≤ j) (h : HadamardProduct F)
    (hnz : F.value (2 * (j : ℂ)) ≠ 0)
    (hd : DifferentiableAt ℂ F.value (2 * (j : ℂ))) :
    HasSum (fun i : ZeroIndex F => poisson j (zeroValue F i))
      (axis (rCount m n) (cCount m n) j (ES.logDiscK m n) +
        (logDeriv F.value (2 * (j : ℂ))).re) := by
  obtain ⟨Q,A,B,hc,hs,hlim⟩ := h
  obtain ⟨hq,hr⟩ := genus_at hlim
  have hstrip (z : ℂ) (hz : InCriticalStrip z) :
      Q z = completed (rCount m n) (cCount m n) (ES.logDiscK m n) F.value z := by
    refine hc z hz.1 ?_
    intro he
    have he' := hz.2
    rw [he, Complex.one_re] at he'
    exact lt_irrefl _ he'
  obtain ⟨τ,ht⟩ := reflected_zeros hq hs hstrip
  let x := 2 * (j : ℂ)
  have heq : Q =ᶠ[𝓝 x] completed (rCount m n) (cCount m n) (ES.logDiscK m n) F.value := by
    filter_upwards [right_open.mem_nhds (sample_right hj)] with z hz
    change 1 < z.re at hz
    refine hc z (zero_lt_one.trans hz) ?_
    intro h1
    rw [h1, Complex.one_re] at hz
    exact lt_irrefl _ hz
  obtain ⟨hc₀,hc₁⟩ := completion_at (r := rCount m n) (c := cCount m n)
    hj (ES.logDiscK m n) F.value hd hnz
  have hx : Q x ≠ 0 := by rw [heq.eq_of_nhds]; exact hc₀
  have hy : Q (1 - x) ≠ 0 := by rw [hs x]; exact hx
  have hpair := (hr x hx).sub (hr (1 - x) hy)
  rw [reflected_deriv hq hs x,
    show logDeriv Q x - B - (-logDeriv Q x - B) = logDeriv Q x + logDeriv Q x by ring] at hpair
  have hld := (logDeriv_congr_nhds heq).eq_of_nhds
  dsimp only [x] at hld
  rw [← hc₁, ← hld]
  refine poisson_of_difference hj τ ht ?_
  exact hpair.congr_fun (fun i =>
    genus_difference (x := x) (ρ := zeroValue F i) (sample_right hj) i.1.property.1)

/-- Full axis identity from the two locally uniform products, without field RH. -/
theorem axis_of_products (hm : 2 ≤ m) (hn : 1 ≤ n) (he : EulerProduct m n)
    (hh : HadamardProduct F) : AxisIdentity F := by
  intro j hj
  obtain ⟨hnz,hd,hs⟩ := euler_at hm hn hj he F
  refine ⟨_,hs,?_⟩
  rw [sub_neg_eq_add]
  exact poisson_at hj hh hnz hd

end FrontierPrime.AU
