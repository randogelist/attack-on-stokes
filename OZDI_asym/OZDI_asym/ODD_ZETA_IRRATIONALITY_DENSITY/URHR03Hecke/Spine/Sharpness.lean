import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHR03Hecke.Spine.Products
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
The comparison for each character is fixed before a zero is chosen.
This distinction is necessary. A zero-dependent translate can cover
any mark on the line. The final example separates the two model
requirements even for a nonempty family of actual functions.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.R03

open LanglandsAssembly TheEndOfRH Infrastructure

/-- Arbitrary imaginary translations fill the line point by point. The
character and its translation can depend on the chosen point. -/
theorem twist_zero_iff (s : ℂ) :
    (∃ T, WX01.twistedCharacters.marked.nontrivialZero T s) ↔
      s.re = (1 : ℝ) / 2 := by
  constructor
  · rintro ⟨T, hz⟩
    exact twists_line T s hz
  · intro h
    have hs : InCriticalStrip s := by
      unfold InCriticalStrip
      rw [h]
      norm_num
    obtain ⟨d, w, hw, half⟩ := O04.primitive_line_point
    obtain ⟨P, hp⟩ := (WX01.twisted_mark_iff hs).mpr ⟨d, w, hw, half.trans h.symm⟩
    exact WX01.primitive_cover P s hp

/-- A pointwise zero cover by arbitrary twists would simply restate
the line law. It cannot replace a fixed arithmetic presentation. -/
theorem twist_cover_iff_line (H : StripLFamily) :
    ZeroCover H.marked WX01.twistedCharacters.marked ↔ H.RH :=
  ⟨fun h L s hz => (twist_zero_iff s).mp (h L s hz),
    fun h L s hz => (twist_zero_iff s).mpr (h L s hz)⟩

theorem twist_model_hits_line {U : GrandRHArithmeticSkeleton.AutomorphicUniverse}
    (model : O04.GL1Model WX01.twistedCharacters U)
    (s : ℂ) (hs : s.re = (1 : ℝ) / 2) :
    ∃ k : U.NumberField, ∃ π : U.Cuspidal k 1, U.standardL k 1 π s = 0 := by
  obtain ⟨T, hz⟩ := (twist_zero_iff s).mpr hs
  obtain ⟨k, π, matchL⟩ := model T
  exact ⟨k, π, (matchL.zero_iff hz.1).mp hz.2⟩

/-- The subfamily hypothesis can hold when a model of every row
is impossible. No assertion about completeness of U is made. -/
theorem weaker_model_of_missed_point {U : GrandRHArithmeticSkeleton.AutomorphicUniverse}
    (s : ℂ) (hs : s.re = (1 : ℝ) / 2)
    (miss : ∀ k : U.NumberField, ∀ π : U.Cuspidal k 1, U.standardL k 1 π s ≠ 0) :
    O04.GL1Model (remainder WX01.twistedCharacters) U ∧
    ¬ O04.GL1Model WX01.twistedCharacters U := by
  constructor
  · apply (remainder_model_iff WX01.twistedCharacters U).mpr
    intro L h
    exact (h (presented_twist L)).elim
  · intro h
    obtain ⟨k, π, hz⟩ := twist_model_hits_line h s hs
    exact miss k π hz

open Filter
open scoped Topology

/-- A nonzero primitive function cannot vanish on a whole vertical line.
The entire completion avoids the pole of the trivial character. -/
theorem primitive_misses_point (d : PrimitiveDirichletFactor) :
    ∃ s : ℂ, s.re = (1 : ℝ) / 2 ∧ d.value s ≠ 0 := by
  by_contra hn
  let w : ℂ := ((1 / 2 : ℝ) : ℂ)
  let f : ℝ → ℂ := fun t => w + (t : ℂ) * Complex.I
  let V := WX01.twistedCompletion d 0
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    simpa [f] using (ht.mul_const Complex.I).const_add w
  have hit : ∃ᶠ z in 𝓝[≠] w, V z = 0 := by
    intro h
    have hp : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, hpos, hbad⟩ := (hp.and (hf.eventually (eventually_nhdsWithin_iff.mp h))).exists
    have ne : f t ≠ w := by
      intro he
      have hh := congrArg Complex.im he
      simp [f, w, hpos.ne'] at hh
    have hr : (f t).re = (1 : ℝ)/2 := by simp [f, w]
    have hs : InCriticalStrip (f t) := by
      unfold InCriticalStrip
      rw [hr]
      norm_num
    apply hbad ne
    apply (WX01.twistedCompletion_zero_iff d 0 hs).mpr
    have hz : d.value (f t) = 0 := by
      by_contra nz
      exact hn ⟨f t, hr, nz⟩
    simpa [WX01.twistPoint] using hz
  have hv : AnalyticOnNhd ℂ V Set.univ :=
    (WX01.twistedCompletion_entire d 0).differentiableOn.analyticOnNhd isOpen_univ
  have h0 : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ :=
    (differentiableOn_const _).analyticOnNhd isOpen_univ
  obtain ⟨s, hs, nz⟩ := WX03.Cyclotomic.nonzero d
  have hz : V s = 0 :=
    hv.eqOn_of_preconnected_of_frequently_eq h0 isPreconnected_univ
      (Set.mem_univ w) hit (Set.mem_univ s)
  apply nz
  simpa [WX01.twistPoint] using (WX01.twistedCompletion_zero_iff d 0 hs).mp hz

def single (d : PrimitiveDirichletFactor) : GrandRHArithmeticSkeleton.AutomorphicUniverse where
  NumberField := Unit
  Cuspidal := fun _ n => {_a : Unit // n = 1}
  standardL := fun _ _ _ => d.value

theorem single_grand (d : PrimitiveDirichletFactor) :
    GrandRHArithmeticSkeleton.GRAND_RH_on (single d) :=
  fun _ _ _ _ s hl hr hz => literal_dirichlet_line d s ⟨⟨hl, hr⟩, hz⟩

/-- Strictness already occurs for a nonempty one-character comparison family. -/
theorem strict_for_single (d : PrimitiveDirichletFactor) :
    O04.GL1Model (remainder WX01.twistedCharacters) (single d) ∧
    ¬ O04.GL1Model WX01.twistedCharacters (single d) := by
  obtain ⟨s, hs, hn⟩ := primitive_misses_point d
  exact weaker_model_of_missed_point (U := single d) s hs (fun _ _ => hn)

end Secondgen.Admission.OddURH.R03

end
