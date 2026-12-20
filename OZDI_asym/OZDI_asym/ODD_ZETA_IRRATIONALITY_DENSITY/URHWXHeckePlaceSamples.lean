import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePlaceSeries
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePlaceTraces

/-!
# WX-01. Recognizing a standard by local products near two

The place data stay fixed while the sample varies. The test is on the
right of one. Strip values come from the supplied continuation.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH WX02
open scoped Topology Classical

variable {K : Type} [Field K] [NumberField K]

namespace PlaceLog

variable {Q : Finset (Place K)} {a : Place K → ℂ} {V : ℂ → ℂ}

/-- The real samples may be arbitrarily sparse as long as they accumulate at 2. -/
def Samples (Q : Finset (Place K)) (a : Place K → ℂ) (V : ℂ → ℂ) : Prop :=
  ∃ᶠ r : ℝ in 𝓝[>] (2 : ℝ), HasProd (twistedFactor Q a r) (V r)

private theorem analytic_exp {b : ℕ → ℂ}
    (h : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s) :
    AnalyticOnNhd ℂ (fun s => Complex.exp (LSeries b s)) {s : ℂ | 1 < s.re} := by
  have hb : LSeries.abscissaOfAbsConv b ≤ ((1 : ℝ) : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => h x hx
  exact fun z hz => (LSeries_analyticOnNhd b z
    (hb.trans_lt (EReal.coe_lt_coe_iff.mpr hz))).cexp'

theorem Samples.expansion (h : Samples Q a V) (ha : ∀ v ∉ Q, ‖a v‖ ≤ 1)
    (hv : AnalyticOnNhd ℂ V {z : ℂ | 1 < z.re}) :
    WX03.EulerLog (coeff (retain Q a)) V := by
  have ht : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto (2 : ℝ)).mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun r hr => ?_
      exact fun he => (show 2 < r from hr).ne' (Complex.ofReal_injective he)
  have he : Set.EqOn V (fun s => Complex.exp (LSeries (coeff (retain Q a)) s))
      {z : ℂ | 1 < z.re} := by
    refine hv.eqOn_of_preconnected_of_frequently_eq
      (analytic_exp (fun _ hz => summable (retain_le ha) hz))
      (convex_halfSpace_re_gt 1).isPreconnected (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re}) ?_
    apply ht.frequently
    have hr : ∀ᶠ r : ℝ in 𝓝[>] (2 : ℝ), 2 < r := self_mem_nhdsWithin
    refine (h.and_eventually hr).mono ?_
    rintro r ⟨hp, hgt⟩
    have hs : 1 < (r : ℂ).re := one_lt_two.trans hgt
    exact hp.unique (hasProd_outside ha hs)
  exact ⟨coeff_vanish _ not_isPrimePow_one, fun z hz =>
    ⟨summable (retain_le ha) hz, he hz⟩⟩

/-- For an existing branch its normalization already gives analyticity on
the right. Sampling determines every positive coefficient of that branch. -/
theorem Samples.coeff_eq {B : EulerBranch} (h : Samples Q a B.value)
    (ha : ∀ v ∉ Q, ‖a v‖ ≤ 1) {n : ℕ} (hn : n ≠ 0) :
    B.coeff n = coeff (retain Q a) n := by
  let W := fun s => Complex.exp (LSeries B.coeff s)
  have hw : AnalyticOnNhd ℂ W {z : ℂ | 1 < z.re} :=
    analytic_exp fun s hs => (B.expansion.right s hs).1
  have he : ∀ z : ℂ, 1 < z.re → B.value z = W z :=
    fun z hz => (B.expansion.right z hz).2
  have hs : Samples Q a W := by
    have hr : ∀ᶠ r : ℝ in 𝓝[>] (2 : ℝ), 2 < r := self_mem_nhdsWithin
    refine (h.and_eventually hr).mono ?_
    rintro r ⟨hp, hgt⟩
    rw [← he r (one_lt_two.trans hgt)]
    exact hp
  exact B.expansion.coeff_eq (hs.expansion ha hw) he hn

end PlaceLog

/-- A single possible boundary pole allows a real spectral translation. -/
structure PlaceStandard (K : Type) [Field K] [NumberField K] where
  value : ℂ → ℂ
  pole : ℂ
  on_edge : pole.re = 1
  regular : DifferentiableOn ℂ value ({pole}ᶜ : Set ℂ)
  deleted : Finset (Place K)
  param : Place K → ℂ
  bounded : ∀ v ∉ deleted, ‖param v‖ ≤ 1
  samples : PlaceLog.Samples deleted param value

namespace PlaceStandard

variable (S : PlaceStandard K)

def branch : EulerBranch where
  value := S.value
  coeff := PlaceLog.coeff (PlaceLog.retain S.deleted S.param)
  expansion := S.samples.expansion S.bounded fun z hz =>
    S.regular.analyticOnNhd isOpen_compl_singleton z (by
      intro he
      exact (ne_of_gt (show 1 < z.re from hz)) ((congrArg Complex.re he).trans S.on_edge))
  strip := fun z hz => S.regular.analyticOnNhd isOpen_compl_singleton z
    (fun he => hz.2.ne ((congrArg Complex.re he).trans S.on_edge))
  edge := by
    filter_upwards [eventually_gt_atTop S.pole.im] with t ht
    exact S.regular.analyticOnNhd isOpen_compl_singleton _ fun he =>
      ht.ne' (congrArg Complex.im he)

/-- A concrete instance for every supplied Dedekind continuation and
any finite deletion, with its correction included in the standard. -/
def dedekind (D : DedekindContinuation K) (Q : Finset (Place K)) : PlaceStandard K where
  value := fun s => D.value s * correction Q s
  pole := 1
  on_edge := Complex.one_re
  regular := D.holomorphic.mul (correction_entire Q).differentiableOn
  deleted := Q
  param := fun _ => 1
  bounded := by simp
  samples := by
    apply Eventually.frequently
    refine eventually_nhdsWithin_of_forall fun r hr => ?_
    have hs : 1 < (r : ℂ).re := one_lt_two.trans (show 2 < r from hr)
    change HasProd (twistedFactor Q (fun _ => 1) r) (D.value r * correction Q r)
    have hfac : twistedFactor Q (fun _ => 1) r = localFactor Q r := by
      funext v
      simp [twistedFactor, localFactor]
    rw [D.euler_agreement r hs, hfac]
    exact trivial_euler Q hs

end PlaceStandard

#print axioms PlaceLog.Samples.expansion
#print axioms PlaceLog.Samples.coeff_eq
#print axioms PlaceStandard.branch
#print axioms PlaceStandard.dedekind

end Secondgen.Admission.OddURH.WX01

end
