import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandCharacters
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHCompactGRH
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSelectedRealization.main

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.ProjectAttachment

open Filter LanglandsAssembly TheEndOfRH
open LanglandsAssembly.PoissonLelongTopLevel WX06
open scoped Topology

variable {Z W : ℂ → Prop}

/-- The two completed objects already supply prime-power support.
Only the first powers need eventual equality. -/
theorem match_of_primes (c : GrandReadout.Completed W) (a : GrandReadout.Completed Z)
    (good : ∀ᶠ p : ℕ in atTop, p.Prime → c.coeff p = a.coeff p)
    (high : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ, p.Prime → ∀ m : ℕ, 2 ≤ m →
      ‖c.coeff (p ^ m) - a.coeff (p ^ m)‖ ≤ C) :
    WX01.PrimeMatch c.coeff a.coeff 2 := by
  refine ⟨?_, ?_, high⟩
  · intro n hn
    by_contra hp
    have hc : c.coeff n = 0 := by
      by_contra h
      exact hp (c.support n h)
    have ha : a.coeff n = 0 := by
      by_contra h
      exact hp (a.support n h)
    exact hn (hc.trans ha.symm)
  · filter_upwards [good] with p hp
    intro h m hm hm'
    have he : m = 1 := by omega
    simpa only [he, pow_one] using hp h

/-- Continue the identity for the two completed functions. A right-hand
zero of a forces a zero of c even if the analytic multiplier vanishes. -/
theorem completed_right_mark (a : GrandReadout.Completed Z) (c : GrandReadout.Completed W)
    (h : WX01.PrimeMatch c.coeff a.coeff 2)
    (U : ℂ → ℂ) (hu : AnalyticOnNhd ℂ U {s : ℂ | 1/2 < s.re})
    (hg : c.factor =ᶠ[𝓝 (3:ℂ)] U * a.factor) :
    ∀ s : ℂ, Z s → 1/2 < s.re → W s := by
  let Ω := {z : ℂ | 1/2 < z.re}
  let F := fun z => U z * a.value z * Complex.exp (LSeries (c.coeff - a.coeff) z)
  have hf : AnalyticOnNhd ℂ F Ω := by
    intro z hz
    change 1/2 < z.re at hz
    have hr : AnalyticAt ℂ (LSeries (c.coeff - a.coeff)) z :=
      h.analytic (by decide) (by simpa using hz)
    exact ((hu z hz).mul (a.entire.analyticAt z)).mul hr.cexp'
  have hc : AnalyticOnNhd ℂ c.value Ω := fun z _ => c.entire.analyticAt z
  have he : Set.EqOn c.value F Ω := by
    have hm : (3:ℂ) ∈ Ω := by norm_num [Ω]
    refine hc.eqOn_of_preconnected_of_eventuallyEq hf
      (convex_halfSpace_re_gt (1/2)).isPreconnected hm ?_
    have h3 : 1 < (3:ℂ).re := by norm_num
    filter_upwards [hg, (Complex.continuous_re.tendsto (3:ℂ)).eventually
      (Ioi_mem_nhds h3)] with z hz hr
    have hx : Complex.exp (LSeries a.coeff z) *
        Complex.exp (LSeries (c.coeff - a.coeff) z) = Complex.exp (LSeries c.coeff z) := by
      rw [LSeries_sub (c.expansion.right z hr).1 (a.expansion.right z hr).1,
        ← Complex.exp_add, add_comm, sub_add_cancel]
    dsimp only [F]
    rw [c.right hr, a.right hr, hz, Pi.mul_apply, ← hx]
    ring
  intro s hs hr
  apply (c.marks s).mpr
  rw [he (show s ∈ Ω from hr)]
  simp [F, (a.marks s).mp hs]

/-- The comparator has its own marked predicate W. No equality with the
selected predicate Z is required. The germ compares the factors at 3. -/
def CharacterMatch (a : GrandReadout.Completed Z) : Prop :=
  ∃ (W : ℂ → Prop) (c : GrandReadout.CharacterPresentation W),
    WX01.PrimeMatch c.object.coeff a.coeff 2 ∧
    ∃ U : ℂ → ℂ, AnalyticOnNhd ℂ U {s : ℂ | 1/2 < s.re} ∧
      c.object.factor =ᶠ[𝓝 (3:ℂ)] U * a.factor

theorem character_line (a : GrandReadout.Completed Z) (h : CharacterMatch a) :
    ∀ s, Z s → s.re = (1:ℝ)/2 := by
  obtain ⟨W, c, hp, U, hu, hg⟩ := h
  apply (a.completion.fe.reflectLeft a.completion.marks).iff_no_right.mpr
  intro s hs hr
  have hw : W s := completed_right_mark a c.object hp U hu hg s hs hr
  obtain ⟨i, hi⟩ := (c.marks s).mp hw
  have he := (GrandReadout.Primitive.all_marks_iff.mpr literal_primitive)
    (c.term i).primitive (c.term i).shift s hi
  exact hr.ne he.symm

#print axioms match_of_primes
#print axioms completed_right_mark
#print axioms character_line

end Secondgen.Admission.OddURH.ProjectAttachment

end
