import TheEndOfRH.LiteratureRH.Descent.DedekindReflection

/-! Under URH, a quotient with covered denominators needs a cancellation
test only at actual denominator zeros on the central line. A sequence of
bounded values approaching the point is enough, even tangentially. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.DedekindCentral
open LanglandsAssembly Filter DedekindReflection DedekindEdge
open scoped Topology

variable {f : ℂ → ℂ} {s : ℂ} {U : UniversalCompletedLFamily}

def BoundedVisits (f : ℂ → ℂ) (s : ℂ) : Prop :=
  ∃ C : ℝ, ∃ᶠ z in 𝓝[≠] s, ‖f z‖ ≤ C

theorem visits_iff (hm : MeromorphicAt f s) :
    BoundedVisits f s ↔ 0 ≤ meromorphicOrderAt f s := by
  constructor
  · rintro ⟨C, hC⟩
    by_contra! h
    have ht := tendsto_cobounded_of_meromorphicOrderAt_neg h
    rw [← tendsto_norm_atTop_iff_cobounded] at ht
    obtain ⟨z, hz, hn⟩ := (hC.and_eventually (ht.eventually (eventually_gt_atTop C))).exists
    exact (not_lt.mpr hz) hn
  · intro h
    obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hm h
    refine ⟨‖c‖ + 1, ?_⟩
    exact (hc.norm.eventually (ge_mem_nhds (by linarith : ‖c‖ < ‖c‖ + 1))).frequently

structure LocalQuotient (U : UniversalCompletedLFamily) (f : ℂ → ℂ) (s : ℂ) where
  num : ℂ → ℂ
  den : ℂ → ℂ
  top : AnalyticAt ℂ num s
  bottom : AnalyticAt ℂ den s
  agreement : f =ᶠ[𝓝[≠] s] num / den
  covered : den s = 0 → ∃ M : U.Object, U.nontrivialZero M s

theorem test (q : LocalQuotient U f s) (hm : MeromorphicAt f s)
    (hu : UNIVERSAL_RH U) :
    0 ≤ meromorphicOrderAt f s ↔
      (q.den s = 0 → s.re = 1 / 2 → BoundedVisits f s) := by
  refine ⟨fun h _ _ => (visits_iff hm).mpr h, ?_⟩
  intro hc
  by_cases hz : q.den s = 0
  · obtain ⟨M, hM⟩ := q.covered hz
    exact (visits_iff hm).mp (hc hz (hu M s hM))
  · rw [meromorphicOrderAt_congr q.agreement]
    exact (q.top.div q.bottom hz).meromorphicOrderAt_nonneg

abbrev Quotients (U : UniversalCompletedLFamily) (f : ℂ → ℂ) :=
  ∀ (s : ℂ), 1 / 2 ≤ s.re → s.re < 1 → LocalQuotient U f s

def Checks (Q : Quotients U f) : Prop :=
  ∀ (s : ℂ) (hl : 1 / 2 ≤ s.re) (hr : s.re < 1),
    (Q s hl hr).den s = 0 → s.re = 1 / 2 → BoundedVisits f s

theorem half_iff (hm : ∀ s, MeromorphicAt f s) (Q : Quotients U f)
    (hu : UNIVERSAL_RH U) : Half f ↔ Checks Q := by
  constructor
  · intro h s hl hr
    exact (test (Q s hl hr) (hm s) hu).mp (h s hl hr)
  · intro h s hl hr
    exact (test (Q s hl hr) (hm s) hu).mpr (h s hl hr)

variable {K : Type} [Field K] [NumberField K]

theorem field (e : Agrees K f) (hm : ∀ s, MeromorphicAt f s) (hr : Reflects f)
    (F : RHFamilyData) (Q : Quotients (CanonicalProviders.root F) f) (hc : Checks Q)
    (hu : UNIVERSAL_RH (CanonicalProviders.root F)) : DedekindFieldRH K :=
  DedekindReflection.field e hm hr ((half_iff hm Q hu).mpr hc) F hu

#print axioms visits_iff
#print axioms test
#print axioms half_iff
#print axioms field
end TheEndOfRH.LiteratureRH.Descent.DedekindCentral
