import PARTIAL_SCHANUEL.ActualDomainField
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Meromorphic.Order

open Filter Set Topology

noncomputable section

namespace MeromorphicOn.FunctionRing

variable {U : Set ℂ}
  [Fact (IsConnected U)] [(codiscreteWithin U).NeBot]

local notation "K" => MeromorphicOn.functionRing ℂ ℂ U

/-- Zero derivative in the meromorphic function field is exactly
codiscrete vanishing of the derivative of the chosen representative. -/
theorem meromorphicDeriv_eq_zero_iff (a : K) :
    meromorphicDeriv a = 0 ↔
      deriv (representative a) =ᶠ[codiscreteWithin U] (0 : ℂ) := by
  constructor
  · intro h
    have hg : (deriv (representative a) :
        Germ (codiscreteWithin U) ℂ) = 0 := congrArg Subtype.val h
    exact Germ.coe_eq.mp hg
  · intro h
    apply Subtype.ext
    exact Germ.coe_eq.mpr h

/-- Every meromorphic function on a nontrivial codiscrete domain has
at least one point of analyticity inside the domain. -/
theorem exists_analytic_point (f : ℂ → ℂ) (hf : MeromorphicOn f U) :
    ∃ x ∈ U, AnalyticAt ℂ f x := by
  have ha : ∀ᶠ x in codiscreteWithin U, AnalyticAt ℂ f x :=
    hf.analyticAt_mem_codiscreteWithin
  have hu : ∀ᶠ x in codiscreteWithin U, x ∈ U :=
    Filter.self_mem_codiscreteWithin U
  obtain ⟨x, hax, hux⟩ := (ha.and hu).exists
  exact ⟨x, hux, hax⟩

/-- Codiscrete vanishing of a function on an open domain gives
vanishing on every punctured neighborhood centered inside the domain. -/
theorem deriv_eventually_zero_nhdsNE
    (f : ℂ → ℂ) (hU : IsOpen U) {x : ℂ} (hx : x ∈ U)
    (hderiv : deriv f =ᶠ[codiscreteWithin U] (0 : ℂ)) :
    deriv f =ᶠ[𝓝[≠] x] (0 : ℂ) := by
  have hset : {z | deriv f z = 0} ∈ codiscreteWithin U := hderiv
  have hp := (mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hset) x hx
  filter_upwards [hp, hU.mem_nhds hx] with z hz hzU
  rcases hz with hz | hz
  · exact hz
  · exact (hz hzU).elim

/-- At an analytic point, punctured-neighborhood vanishing of the derivative
upgrades to full-neighborhood vanishing by the isolated-zero theorem. -/
theorem deriv_eventually_zero_nhds
    (f : ℂ → ℂ) {x : ℂ} (hf : AnalyticAt ℂ f x)
    (hpunct : deriv f =ᶠ[𝓝[≠] x] (0 : ℂ)) :
    ∀ᶠ z in 𝓝 x, deriv f z = 0 := by
  apply (hf.deriv.frequently_zero_iff_eventually_zero).mp
  exact hpunct.frequently


/-- A meromorphic representative whose derivative vanishes as a germ is
constant on a genuine neighborhood of any point where it is analytic. -/
theorem exists_local_constant_of_deriv_eventually_zero
    (f : ℂ → ℂ) (hU : IsOpen U) {x : ℂ} (hx : x ∈ U)
    (hf : AnalyticAt ℂ f x)
    (hzero : ∀ᶠ z in 𝓝 x, deriv f z = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ c : ℂ,
      Metric.ball x r ⊆ U ∧
      ∀ z ∈ Metric.ball x r, f z = c := by
  obtain ⟨r₁, hr₁, h₁⟩ := hf.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, h₂⟩ :=
    Metric.mem_nhds_iff.mp (show {z : ℂ | deriv f z = 0} ∈ 𝓝 x from hzero)
  obtain ⟨r₃, hr₃, h₃⟩ :=
    Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let r : ℝ := min r₁ (min r₂ r₃) / 2
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have hle₁ : r ≤ r₁ := by
    dsimp [r]
    linarith [min_le_left r₁ (min r₂ r₃)]
  have hle₂ : r ≤ r₂ := by
    dsimp [r]
    have := min_le_right r₁ (min r₂ r₃)
    have := min_le_left r₂ r₃
    linarith
  have hle₃ : r ≤ r₃ := by
    dsimp [r]
    have := min_le_right r₁ (min r₂ r₃)
    have := min_le_right r₂ r₃
    linarith
  have hballU : Metric.ball x r ⊆ U :=
    (Metric.ball_subset_ball hle₃).trans h₃
  have hballAnalytic : AnalyticOnNhd ℂ f (Metric.ball x r) :=
    h₁.mono (Metric.ball_subset_ball hle₁)
  have hballDiff : DifferentiableOn ℂ f (Metric.ball x r) :=
    hballAnalytic.differentiableOn
  have hballDeriv : (Metric.ball x r).EqOn (deriv f) 0 := by
    intro z hz
    exact h₂ (Metric.ball_subset_ball hle₂ hz)
  obtain ⟨c, hc⟩ :=
    IsOpen.exists_is_const_of_deriv_eq_zero Metric.isOpen_ball
      (convex_ball x r).isPreconnected hballDiff hballDeriv
  exact ⟨r, hr, c, hballU, hc⟩


/-- If a meromorphic function is constant on a neighborhood of one point
of a connected domain, it is the same constant as a meromorphic germ
throughout the domain. -/
theorem meromorphic_eq_const_of_local_eq
    (f : ℂ → ℂ) (hf : MeromorphicOn f U)
    (hU : IsConnected U) {x : ℂ} (hx : x ∈ U)
    {r : ℝ} (hr : 0 < r) (c : ℂ)
    (hlocal : ∀ z ∈ Metric.ball x r, f z = c) :
    (f : Germ (codiscreteWithin U) ℂ) =
      (fun _ : ℂ => c : ℂ → ℂ) := by
  let g : ℂ → ℂ := fun z => f z - c
  have hg : MeromorphicOn g U :=
    hf.sub (MeromorphicOn.const c)
  have hzeroNhds : g =ᶠ[𝓝 x] (0 : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds hr] with z hz
    simp [g, hlocal z hz]
  have hzeroPunct : g =ᶠ[𝓝[≠] x] (0 : ℂ) :=
    hzeroNhds.filter_mono nhdsWithin_le_nhds
  have htop : meromorphicOrderAt g x = ⊤ :=
    meromorphicOrderAt_eq_top_iff.mpr hzeroPunct
  have hnot : ¬ ∃ y ∈ U, meromorphicOrderAt g y ≠ ⊤ := by
    intro h
    have hall := (hg.exists_meromorphicOrderAt_ne_top_iff_forall_mem hU).mp h
    exact hall x hx htop
  have htopAll : ∀ y ∈ U, meromorphicOrderAt g y = ⊤ := by
    intro y hy
    by_contra hne
    exact hnot ⟨y, hy, hne⟩
  have hcodiscrete : {z | g z = 0} ∈ codiscreteWithin U := by
    rw [mem_codiscreteWithin_iff_forall_mem_nhdsNE]
    intro y hy
    exact Filter.mem_of_superset
      (meromorphicOrderAt_eq_top_iff.mp (htopAll y hy))
      (by intro z hz; exact Or.inl hz)
  have hEq : f =ᶠ[codiscreteWithin U] (fun _ : ℂ => c) := by
    filter_upwards [hcodiscrete] with z hz
    exact sub_eq_zero.mp (by simpa [g] using hz)
  exact Germ.coe_eq.mpr hEq

/-- The constant-field implication in the meromorphic function field:
zero derivative forces the element to be represented by a complex constant. -/
theorem exists_const_of_meromorphicDeriv_eq_zero (a : K)
    (hD : meromorphicDeriv a = 0)
    (hU : IsOpen U) (hconn : IsConnected U) :
    ∃ c : ℂ, a =
      ⟨(fun _ : ℂ => c : ℂ → ℂ),
        MeromorphicOn.coe_mem_functionRing (MeromorphicOn.const c)⟩ := by
  obtain ⟨x, hx, hax⟩ :=
    exists_analytic_point (representative a) (representative_meromorphic a)
  have hderivCodiscrete :=
    (meromorphicDeriv_eq_zero_iff a).mp hD
  have hpunct := deriv_eventually_zero_nhdsNE
    (representative a) hU hx hderivCodiscrete
  have hnhds := deriv_eventually_zero_nhds
    (representative a) hax hpunct
  obtain ⟨r, hr, c, hballU, hlocal⟩ :=
    exists_local_constant_of_deriv_eventually_zero
      (representative a) hU hx hax hnhds
  have hrep := meromorphic_eq_const_of_local_eq
    (representative a) (representative_meromorphic a) hconn hx hr c hlocal
  refine ⟨c, ?_⟩
  apply Subtype.ext
  exact (representative_germ a).symm.trans hrep

end MeromorphicOn.FunctionRing

end

namespace NumberTheory.FrontdoorSpecialisation2.PartialSchanuel

/-- On the actual FDSP₂ half-plane, the constants of the descended
meromorphic derivation are precisely the complex constant germs. -/
theorem branchMeromorphicDeriv_constant_field (rho : ℝ)
    (a : branchMeromorphicField rho)
    (hD : MeromorphicOn.FunctionRing.meromorphicDeriv a = 0) :
    ∃ c : ℂ, a =
      ⟨(fun _ : ℂ => c : ℂ → ℂ),
        MeromorphicOn.coe_mem_functionRing (MeromorphicOn.const c)⟩ := by
  letI : Fact (IsConnected (branchDomain rho)) :=
    ⟨branchDomain_connected rho⟩
  letI : (codiscreteWithin (branchDomain rho)).NeBot :=
    branchDomain_codiscrete_neBot rho
  exact MeromorphicOn.FunctionRing.exists_const_of_meromorphicDeriv_eq_zero
    a hD (branchDomain_open rho) (branchDomain_connected rho)

end NumberTheory.FrontdoorSpecialisation2.PartialSchanuel
