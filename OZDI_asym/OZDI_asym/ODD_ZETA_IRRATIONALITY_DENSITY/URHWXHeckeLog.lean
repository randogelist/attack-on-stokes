import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeTwist
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Meromorphic.IsolatedZeros
import Mathlib.Analysis.Meromorphic.Order

/-!
# WX-01. Grand witnesses from local logarithmic derivative identities

The comparison permits finite signed combinations, a correction regular on
the strip and independent constant normalizations. Agreement on a sequence
accumulating inside a common meromorphic domain suffices. The input must
use actual selected Grand data with the indicated one-way zero readout.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel
open scoped Topology

/-- Continue equality of meromorphic functions as equality on punctured
neighborhoods. Values assigned by totalized division at poles play no role. -/
theorem meromorphic_match {U : Set ℂ} {A B : ℂ → ℂ} {a s : ℂ}
    (hU : IsPreconnected U) (hA : MeromorphicOn A U) (hB : MeromorphicOn B U)
    (ha : a ∈ U) (hs : s ∈ U) (samples : ∃ᶠ z in 𝓝[≠] a, A z = B z) :
    A =ᶠ[𝓝[≠] s] B := by
  have hd : MeromorphicOn (A - B) U := fun z hz => (hA z hz).sub (hB z hz)
  have ht : meromorphicOrderAt (A - B) a = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    apply (hd a ha).frequently_zero_iff_eventuallyEq_zero.mp
    exact samples.mono fun _ hz => sub_eq_zero.mpr hz
  have ht' : meromorphicOrderAt (A - B) s = ⊤ := by
    by_contra hn
    exact hd.meromorphicOrderAt_ne_top_of_isPreconnected hU hs ha hn ht
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp ht'] with z hz
  exact sub_eq_zero.mp hz

private theorem strip_open : IsOpen {s : ℂ | InCriticalStrip s} :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)

private theorem strip_preconnected : IsPreconnected {z : ℂ | InCriticalStrip z} :=
  ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)).isPreconnected

/-- StripLFamily.nonzero excludes an identically zero germ even at a
multiple zero. The order of the logarithmic derivative is always -1. -/
theorem logDeriv_order_at_zero {f : ℂ → ℂ}
    (hol : DifferentiableOn ℂ f {z | InCriticalStrip z})
    (nz : ∃ z, InCriticalStrip z ∧ f z ≠ 0)
    {s : ℂ} (hs : InCriticalStrip s) (hz : f s = 0) :
    meromorphicOrderAt (logDeriv f) s = -1 := by
  have hf := hol.analyticOnNhd strip_open
  have hm := (hf s hs).meromorphicAt
  have ht : Tendsto f (𝓝[≠] s) (𝓝 0) := by
    have hc : Tendsto f (𝓝[≠] s) (𝓝 (f s)) :=
      (hf s hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rwa [hz] at hc
  have hp := (tendsto_zero_iff_meromorphicOrderAt_pos hm).mp ht
  refine meromorphicOrderAt_logDeriv_eq_neg_one hm hp.ne' ?_
  intro htop
  have he := hf.eqOn_zero_of_preconnected_of_frequently_eq_zero strip_preconnected hs
    (meromorphicOrderAt_eq_top_iff.mp htop).frequently
  obtain ⟨z, hstrip, hn⟩ := nz
  exact hn (he hstrip)

/-- One-way readout only for the chosen factors, in the uncentered s coordinate. -/
structure GrandLogSum (F : LanglandsFamily) where
  count : ℕ
  datum : Fin count → F.Datum
  weight : Fin count → ℂ
  W : Fin count → ℂ → ℂ
  entire : ∀ i, Differentiable ℂ (W i)
  mark : ∀ i s, InCriticalStrip s → W i s = 0 → F.nontrivialZero (datum i) s

variable {F : LanglandsFamily}

def GrandLogSum.value (P : GrandLogSum F) : ℂ → ℂ :=
  ∑ i, (fun _ : ℂ => P.weight i) * logDeriv (P.W i)

theorem GrandLogSum.meromorphic (P : GrandLogSum F) (s : ℂ) :
    MeromorphicAt P.value s := by
  unfold GrandLogSum.value
  refine MeromorphicAt.sum fun i _ => ?_
  exact (MeromorphicAt.const _ _).mul ((P.entire i).analyticAt s).meromorphicAt.logDeriv

theorem GrandLogSum.witness (P : GrandLogSum F) {s : ℂ} (hs : InCriticalStrip s)
    (h : ¬ AnalyticAt ℂ P.value s) : ∃ g, F.nontrivialZero g s := by
  by_contra hn
  apply h
  unfold GrandLogSum.value
  refine Finset.analyticAt_sum _ fun i _ => ?_
  have hi := (P.entire i).analyticAt s
  have hne : P.W i s ≠ 0 := fun hz => hn ⟨P.datum i, P.mark i s hs hz⟩
  exact analyticAt_const.mul (hi.deriv.div hi hne)

/-- Reuse an existing WX-04 adapter when available. No reflection or
numerical readout is used. -/
def GrandLogSum.ofAdapter (G : GlobalPLSIAdapter F.nontrivialZero)
    {n : ℕ} (g : Fin n → F.Datum) (c : Fin n → ℂ) : GrandLogSum F where
  count := n
  datum := g
  weight := c
  W := fun i s => (G.data (g i)).F (s - 1/2)
  entire := fun i => (G.analytic (g i)).entire.comp (differentiable_id.sub_const _)
  mark := by
    intro i s _ hz
    obtain ⟨w, hw, he⟩ := G.no_extra_zeros (g i) _ hz
    have heq : s = w := by
      apply Complex.ext
      · have hr := congrArg Complex.re he
        norm_num [PoissonLelong.center] at hr
        linarith
      · simpa [PoissonLelong.center] using congrArg Complex.im he
    rw [heq]
    exact hw

/-- The domain can be the strip itself or extend to a right-hand anchor.
Its correction can have poles away from the strip. -/
structure LogLift (F : LanglandsFamily) (f : ℂ → ℂ) where
  domain : Set ℂ
  connected : IsPreconnected domain
  contains : ∀ s, InCriticalStrip s → s ∈ domain
  V : ℂ → ℂ
  meromorphic : MeromorphicOn V domain
  agrees : ∀ s, InCriticalStrip s → V s = f s
  factors : GrandLogSum F
  correction : ℂ → ℂ
  continuation : MeromorphicOn correction domain
  regular : ∀ s, InCriticalStrip s → AnalyticAt ℂ correction s
  anchor : ℂ
  inside : anchor ∈ domain
  samples : ∃ᶠ z in 𝓝[≠] anchor, logDeriv V z = (correction + factors.value) z

/-- An interior comparison needs no continuation of the selected Hecke
function beyond the domain already provided by StripLFamily. -/
def LogLift.onStrip (H : StripLFamily) (L : H.Object) (P : GrandLogSum F)
    {B : ℂ → ℂ} (hB : ∀ s, InCriticalStrip s → AnalyticAt ℂ B s)
    {a : ℂ} (ha : InCriticalStrip a)
    (he : ∃ᶠ z in 𝓝[≠] a, logDeriv (H.value L) z = (B + P.value) z) :
    LogLift F (H.value L) where
  domain := {z | InCriticalStrip z}
  connected := strip_preconnected
  contains := fun _ h => h
  V := H.value L
  meromorphic := ((H.holomorphic L).analyticOnNhd strip_open).meromorphicOn
  agrees := fun _ _ => rfl
  factors := P
  correction := B
  continuation := fun s h => (hB s h).meromorphicAt
  regular := hB
  anchor := a
  inside := ha
  samples := he

theorem LogLift.transfer {f : ℂ → ℂ} (M : LogLift F f)
    (hol : DifferentiableOn ℂ f {z | InCriticalStrip z})
    (nz : ∃ z, InCriticalStrip z ∧ f z ≠ 0)
    {s : ℂ} (hs : InCriticalStrip s) (hz : f s = 0) :
    ∃ g, F.nontrivialZero g s := by
  have hd : MeromorphicOn (logDeriv M.V) M.domain :=
    fun z h => (M.meromorphic z h).logDeriv
  have hr : MeromorphicOn (M.correction + M.factors.value) M.domain :=
    fun z h => (M.continuation z h).add (M.factors.meromorphic z)
  have he := meromorphic_match M.connected hd hr M.inside (M.contains s hs) M.samples
  obtain ⟨z, hstrip, hn⟩ := nz
  have hn' : M.V z ≠ 0 := by rwa [M.agrees z hstrip]
  have hp := logDeriv_order_at_zero (hol.congr M.agrees) ⟨z, hstrip, hn'⟩ hs
    ((M.agrees s hs).trans hz)
  apply M.factors.witness hs
  intro ha
  have hnon := ((M.regular s hs).add ha).meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr he, hp] at hnon
  have hneg : (-1 : WithTop ℤ) < 0 :=
    WithTop.coe_lt_coe.mpr (by decide : (-1 : ℤ) < 0)
  exact (not_le_of_gt hneg) hnon

/-- This route applies to any strip family, without a Dirichlet presentation. -/
theorem log_cover {H : StripLFamily}
    (liftL : ∀ L : H.Object, Nonempty (LogLift F (H.value L))) :
    ZeroCover H.marked (grandMarked F) := by
  intro L s hz
  change InCriticalStrip s ∧ H.value L s = 0 at hz
  obtain ⟨M⟩ := liftL L
  exact M.transfer (H.holomorphic L) (H.nonzero L) hz.1 hz.2

/-- Compare the actual entire completions at points accumulating at 3.
Only the list of Grand factors and the correction need to be identified. -/
def PrimitiveLogImages (F : LanglandsFamily) : Prop :=
  ∀ (d : PrimitiveDirichletFactor) (t : ℝ), ∃ P : GrandLogSum F, ∃ B : ℂ → ℂ,
    Meromorphic B ∧ (∀ s, InCriticalStrip s → AnalyticAt ℂ B s) ∧
    ∃ᶠ z in 𝓝[≠] (3 : ℂ), logDeriv (twistedCompletion d t) z = (B + P.value) z

theorem primitive_log_cover (h : PrimitiveLogImages F) :
    ZeroCover twistedPrimitiveMarks (grandMarked F) := by
  intro Q s hz
  change PrimitiveDirichletFactor × ℝ at Q
  obtain ⟨d, t⟩ := Q
  change InCriticalStrip s ∧ twistedCompletion d t s = 0 at hz
  obtain ⟨P, B, hB, hreg, he⟩ := h d t
  have hd := twistedCompletion_entire d t
  let M : LogLift F (twistedCompletion d t) := {
    domain := Set.univ
    connected := isPreconnected_univ
    contains := fun z _ => Set.mem_univ z
    V := twistedCompletion d t
    meromorphic := fun z _ => (hd.analyticAt z).meromorphicAt
    agrees := fun _ _ => rfl
    factors := P
    correction := B
    continuation := fun z _ => hB z
    regular := hreg
    anchor := 3
    inside := Set.mem_univ _
    samples := he
  }
  let T : DirichletTwist := ⟨d.modulus, d.nonzero, d.character, t⟩
  obtain ⟨z, hstrip, hn⟩ := T.nonvanishing_point
  refine M.transfer hd.differentiableOn ⟨z, hstrip, ?_⟩ hz.1 hz.2
  exact fun h0 => hn ((twistedCompletion_zero_iff d t hstrip).mp h0)

/-- Only objects with a zero outside all translated primitive marks need
an additional comparison. This predicate refers solely to the source. -/
def OutsideTwists (f : ℂ → ℂ) : Prop :=
  ∃ s, InCriticalStrip s ∧ f s = 0 ∧
    ∀ (d : PrimitiveDirichletFactor) (w : ℂ), d.value w = 0 → w.re ≠ s.re

theorem product_not_outside {f : ℂ → ℂ} {n : ℕ} (T : Fin n → DirichletTwist)
    (h : OmitsFactors f (fun s => ∏ i, (T i).value s)) : ¬ OutsideTwists f := by
  rintro ⟨s, hs, hz, miss⟩
  obtain ⟨i, hi⟩ := (product_zero T h hs).mp hz
  have hit : ∃ P, twistedPrimitiveMarks.nontrivialZero P s :=
    ⟨((T i).primitive, (T i).shift), hs, hi⟩
  obtain ⟨d, w, hw, hr⟩ := (twisted_mark_iff hs).mp hit
  exact miss d w hw hr

section Selected

variable (prim : PrimitiveLogImages selectedFamilies.grand)
    (other : ∀ L : selectedFamilies.hecke.Object,
      OutsideTwists (selectedFamilies.hecke.value L) →
      Nonempty (LogLift selectedFamilies.grand (selectedFamilies.hecke.value L)))

include prim other

theorem selected_log_cover :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) := by
  apply (selected_cover_iff_outside (primitive_log_cover prim)).mpr
  intro L s hs hz miss
  obtain ⟨M⟩ := other L ⟨s, hs, hz, miss⟩
  exact M.transfer (selectedFamilies.hecke.holomorphic L)
    (selectedFamilies.hecke.nonzero L) hs hz

theorem selected_log_dedekind_cover
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked) :
    ZeroCover (dedekindMarked literalDedekindFamily) (grandMarked selectedFamilies.grand) :=
  h2.trans (selected_log_cover prim other)

def selected_log_providers
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies where
  hecke := selected_log_cover prim other
  dedekind := h2
  classField := h3

theorem selected_log_root {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root (selected_log_cover prim other) h2 h3 h4 h5 h6 h7

end Selected

#print axioms meromorphic_match
#print axioms logDeriv_order_at_zero
#print axioms GrandLogSum.witness
#print axioms GrandLogSum.ofAdapter
#print axioms LogLift.onStrip
#print axioms LogLift.transfer
#print axioms log_cover
#print axioms primitive_log_cover
#print axioms product_not_outside
#print axioms selected_log_cover
#print axioms selected_log_dedekind_cover
#print axioms selected_log_providers
#print axioms selected_log_root

end Secondgen.Admission.OddURH.WX01

end
