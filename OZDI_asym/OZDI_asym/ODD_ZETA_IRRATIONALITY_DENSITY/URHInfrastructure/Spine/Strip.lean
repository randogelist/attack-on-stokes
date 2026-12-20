import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeEulerCases
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandCompleted
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSpine
import DedekindRH.DownwardsFromRoot

/-!
# Reuse the Hecke transfer infrastructure in every represented strip sector

The Grand line law is needed only at the data detected by each comparison.
In the prime route the first-power cutoff suffices because the conclusion
concerns the real parts of zeros. Same-point coverage is not claimed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.Infrastructure

open Filter LanglandsAssembly TheEndOfRH
open scoped Topology

variable {H : StripLFamily} {F : LanglandsFamily}

/-- The completed objects themselves provide the logarithmic summands. -/
def completedLogSum (A : ∀ g, GrandReadout.Completed (F.nontrivialZero g))
    {n : ℕ} (g : Fin n → F.Datum) (c : Fin n → ℂ) : WX01.GrandLogSum F where
  count := n
  datum := g
  weight := c
  W := fun i => (A (g i)).value
  entire := fun i => (A (g i)).entire
  mark := fun i s _ hz => ((A (g i)).marks s).mpr hz

/-- Only the analytic correction and an accumulating comparison remain
once the list and the completed objects have been chosen. -/
theorem log_lift_of_completed (L : H.Object)
    (A : ∀ g, GrandReadout.Completed (F.nontrivialZero g))
    {n : ℕ} (g : Fin n → F.Datum) (c : Fin n → ℂ)
    {B : ℂ → ℂ} (hB : ∀ s, InCriticalStrip s → AnalyticAt ℂ B s)
    {a : ℂ} (ha : InCriticalStrip a)
    (hs : ∃ᶠ z in 𝓝[≠] a, logDeriv (H.value L) z =
      (B + (completedLogSum (F := F) A g c).value) z) :
    Nonempty (WX01.LogLift F (H.value L)) :=
  ⟨WX01.LogLift.onStrip H L (completedLogSum (F := F) A g c) hB ha hs⟩

def StripTest (H : StripLFamily) (F : LanglandsFamily) (L : H.Object) : Prop :=
  Nonempty (WX01.LogLift F (H.value L)) ∨
    WX01.CofinalEuler F (H.value L) ∨
    (Nonempty (WX01.EulerLift F (H.value L) 2) ∧ WX05.SampleTest H L)

def Residual (H : StripLFamily) (F : LanglandsFamily) : Prop :=
  ∀ L, WX01.OutsideTwists (H.value L) → StripTest H F L

/-- An arithmetic partition independent of any putative off-line point. -/
theorem residual_of_cases (h : ∀ L : H.Object,
    (∃ (n : ℕ) (T : Fin n → WX01.DirichletTwist),
      WX01.OmitsFactors (H.value L) (fun s => ∏ i, (T i).value s)) ∨ StripTest H F L) :
    Residual H F := by
  intro L ho
  rcases h L with ⟨n, T, ht⟩ | he
  · exact (WX01.product_not_outside T ht ho).elim
  · exact he

theorem strip_line (hg : GRAND_RH F) (R : Residual H F) : UNIVERSAL_RH H.marked := by
  intro L s hs
  by_contra hn
  have ho : WX01.OutsideTwists (H.value L) := by
    refine ⟨s, hs.1, hs.2, ?_⟩
    intro d w hw he
    have hw' : InCriticalStrip w := by
      rw [InCriticalStrip, he]
      exact hs.1
    exact hn (he.symm.trans (literal_dirichlet_line d w ⟨hw', hw⟩))
  rcases R L ho with logLift | hc | ⟨eulerLift, samples⟩
  · obtain ⟨M⟩ := logLift
    obtain ⟨g, h⟩ := M.transfer (H.holomorphic L) (H.nonzero L) hs.1 hs.2
    exact hn (hg g s h)
  · obtain ⟨g, h⟩ := hc.transfer hs.1 hs.2
    exact hn (hg g s h)
  · obtain ⟨E⟩ := eulerLift
    have line : ∀ t, H.marked.nontrivialZero L t → t.re = (1:ℝ)/2 := by
      apply (WX05.sampleTest_iff.mp samples).iff_no_right.mpr
      intro t ht hr
      obtain ⟨g, h⟩ := E.transfer ht.1 ht.2 (by decide) (by simpa using hr)
      exact hr.ne (hg g t h).symm
    exact hn (line s hs)

/-- Reassemble the existing tagged family directly, without an Artin
provider, finite-Hecke class-field product or motivic signed orders. -/
theorem universal (F : RHFamilyData) (hg : GRAND_RH F.grand)
    (hh : GENERAL_HECKE_GRH F.hecke) (hd : ALL_FIELD_DEDEKIND_RH)
    (hf : FINITE_HECKE_GRH F.finiteHecke) (hm : MOTIVIC_RH F.motivic) :
    UNIVERSAL_RH (canonicalFamily F) := by
  have hD := ALL_FIELD_DEDEKIND_TO_LITERAL_FAMILY hd
  rintro ⟨tag, L⟩
  cases tag with
  | original => exact literal_dirichlet_line L
  | grand => exact hg L
  | generalHecke => exact hh L
  | representedDedekind => exact hD L
  | literalDedekind => exact hD L
  | finiteHecke => exact hf L
  | dirichlet => exact literal_dirichlet_line L
  | motivic => exact hm L

theorem assemble (F : RHFamilyData) (hg : GRAND_RH F.grand)
    (hh : GENERAL_HECKE_GRH F.hecke) (hd : ALL_FIELD_DEDEKIND_RH)
    (hf : FINITE_HECKE_GRH F.finiteHecke) (hm : MOTIVIC_RH F.motivic)
    (b : BrauerOrderSupply F.finiteHecke F.artin) :
    RHOnlyResults (canonicalFamily F) (canonicalData F) :=
  canonical_spine F (universal F hg hh hd hf hm)
    (ALL_FIELD_DEDEKIND_TO_CONTINUATIONS hd) b

#print axioms completedLogSum
#print axioms log_lift_of_completed
#print axioms residual_of_cases
#print axioms strip_line
#print axioms universal
#print axioms assemble

end Secondgen.Admission.OddURH.Infrastructure

end
