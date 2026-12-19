import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHecke
import LanglandsAssembly.AHVRPNTStandardCompletionBridge

/-!
# WX-01. The rational character sector, with all imaginary translates

The conductor map and its reverse on strip marks are independent of Grand.
The final reduction records precisely which points a selected supplier
must still realize. No assertion identifies every Hecke object with a twist.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.AHVRPNTSharpCutoff
open scoped Topology

theorem OmitsFactors.zero_iff {f V : ℂ → ℂ} (h : OmitsFactors f V)
    {s : ℂ} (hs : InCriticalStrip s) : f s = 0 ↔ V s = 0 := by
  constructor
  · intro hz
    obtain ⟨v, hv⟩ := h.recover hs
    rw [hv, hz, mul_zero]
  · intro hz
    obtain ⟨_, _, _, _, he⟩ := h
    rw [he s hs, hz, zero_mul]

def twistPoint (t : ℝ) (s : ℂ) : ℂ := s + (t : ℂ) * Complex.I

theorem twistPoint_strip (t : ℝ) {s : ℂ} (hs : InCriticalStrip s) :
    InCriticalStrip (twistPoint t s) := by
  simpa [InCriticalStrip, twistPoint] using hs

theorem twistPoint_diff (t : ℝ) : Differentiable ℂ (twistPoint t) :=
  differentiable_id.add_const _

/-- All positive levels, including imprimitive presentations. -/
structure DirichletTwist where
  modulus : ℕ
  nonzero : NeZero modulus
  character : DirichletCharacter ℂ modulus
  shift : ℝ

def DirichletTwist.value (T : DirichletTwist) (s : ℂ) : ℂ :=
  let _ : NeZero T.modulus := T.nonzero
  T.character.LFunction (twistPoint T.shift s)

/-- Expose the specific conductor witness used in conductor_model. -/
def DirichletTwist.primitive (T : DirichletTwist) : PrimitiveDirichletFactor :=
  let _ : NeZero T.modulus := T.nonzero
  ⟨T.character.conductor, ⟨T.character.conductor_ne_zero⟩,
    T.character.primitiveCharacter, T.character.primitiveCharacter_isPrimitive⟩

theorem DirichletTwist.modulus_eq (T : DirichletTwist) :
    T.primitive.modulus = T.character.conductor := rfl

/-- The project uses entire xi at conductor one and the conductor-scaled
completed L-function otherwise. The translation acts on the whole function. -/
def twistedCompletion (d : PrimitiveDirichletFactor) (t : ℝ) (s : ℂ) : ℂ :=
  let _ : NeZero d.modulus := d.nonzero
  completion d.character (twistPoint t s)

theorem twistedCompletion_entire (d : PrimitiveDirichletFactor) (t : ℝ) :
    Differentiable ℂ (twistedCompletion d t) := by
  let _ : NeZero d.modulus := d.nonzero
  exact (completion_differentiable d.character).comp (twistPoint_diff t)

/-- The polynomial clearing both poles of completed zeta is invertible
in the open strip. This reverse implication uses primitivity at χ = 1. -/
theorem value_zero_of_completion_zero {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive)
    {s : ℂ} (hs : InCriticalStrip s) (hz : completion χ s = 0) :
    χ.LFunction s = 0 := by
  classical
  have h0 : s ≠ 0 := by
    intro he
    have h := hs.1
    rw [he, Complex.zero_re] at h
    exact lt_irrefl _ h
  by_cases he : χ = 1
  · subst χ
    have hq : q = 1 := by
      have h := (DirichletCharacter.isPrimitive_def _).mp hp
      rw [DirichletCharacter.conductor_one] at h
      exact h.symm
    subst q
    simp only [completion, if_pos rfl] at hz
    have h1 := strip_avoids_pole hs
    have h10 : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
    have hxi : entireRiemannXi s =
        (1 / 2 : ℂ) * s * (s - 1) * completedRiemannZeta s := by
      unfold entireRiemannXi
      rw [completedRiemannZeta_eq]
      field_simp [h0, h10] <;> ring
    rw [hxi] at hz
    have hb : (1 / 2 : ℂ) * s * (s - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) h0) (sub_ne_zero.mpr h1)
    rw [DirichletCharacter.LFunction_modOne_eq, riemannZeta_def_of_ne_zero h0,
      (mul_eq_zero.mp hz).resolve_left hb, zero_div]
  · simp only [completion, if_neg he] at hz
    have hb : (q : ℂ) ^ (s / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (.inl (NeZero.ne (q : ℂ)))
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (.inl h0),
      (mul_eq_zero.mp hz).resolve_left hb, zero_div]

theorem twistedCompletion_zero_iff (d : PrimitiveDirichletFactor) (t : ℝ)
    {s : ℂ} (hs : InCriticalStrip s) :
    twistedCompletion d t s = 0 ↔ d.value (twistPoint t s) = 0 := by
  let _ : NeZero d.modulus := d.nonzero
  have ht := twistPoint_strip t hs
  exact ⟨value_zero_of_completion_zero d.character d.primitive ht,
    AHVRPNTStandardCompletionBridge.completion_eq_zero_of_LFunction_eq_zero
      d.character d.primitive ht.1 ht.2⟩

/-- The resulting equality of zero sets holds separately for each input
character. The mark is s, even though the L-function is evaluated at s + it. -/
theorem DirichletTwist.zero_iff (T : DirichletTwist) {s : ℂ} (hs : InCriticalStrip s) :
    T.value s = 0 ↔ twistedCompletion T.primitive T.shift s = 0 := by
  let _ : NeZero T.modulus := T.nonzero
  let χ := T.character
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have h : OmitsFactors χ.LFunction T.primitive.value := by
    refine ⟨T.modulus.primeFactors, id, fun p => ψ p, fun p hp => ?_, fun w hw => ?_⟩
    · exact ⟨(Nat.prime_of_mem_primeFactors hp).one_lt, ψ.norm_le_one p⟩
    · have he := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
        χ.primitiveCharacter (s := w) (.inr (strip_avoids_pole hw))
      rw [χ.changeLevel_primitiveCharacter] at he
      exact he
  rw [twistedCompletion_zero_iff _ _ hs]
  exact h.zero_iff (twistPoint_strip T.shift hs)

theorem DirichletTwist.nonvanishing_point (T : DirichletTwist) :
    ∃ s, InCriticalStrip s ∧ T.value s ≠ 0 := by
  by_contra hn
  let W := twistedCompletion T.primitive T.shift
  have ho : IsOpen {s : ℂ | InCriticalStrip s} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hm : InCriticalStrip ((1 : ℂ) / 2) := by norm_num [InCriticalStrip]
  have he : W =ᶠ[𝓝 ((1 : ℂ) / 2)] (fun _ => (0 : ℂ)) := by
    filter_upwards [ho.mem_nhds hm] with s hs
    apply (T.zero_iff hs).mp
    by_contra h
    exact hn ⟨s, hs, h⟩
  have hw : AnalyticOnNhd ℂ W Set.univ :=
    (twistedCompletion_entire _ _).differentiableOn.analyticOnNhd isOpen_univ
  have hzero : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) Set.univ :=
    (differentiableOn_const _).analyticOnNhd isOpen_univ
  have hz := congrFun (hw.eq_of_eventuallyEq hzero he) (2 - (T.shift : ℂ) * Complex.I)
  let _ : NeZero T.primitive.modulus := T.primitive.nonzero
  apply AHVRPNTStandardCompletionBridge.completion_two_ne_zero T.primitive.character
  simpa only [W, twistedCompletion, twistPoint, sub_add_cancel] using hz

def twistedCharacters : StripLFamily where
  Object := DirichletTwist
  value := DirichletTwist.value
  holomorphic := by
    intro T s hs
    let _ : NeZero T.modulus := T.nonzero
    have hd := T.character.differentiableAt_LFunction (twistPoint T.shift s)
      (.inl (strip_avoids_pole (twistPoint_strip T.shift hs)))
    exact (hd.comp s (twistPoint_diff T.shift s)).differentiableWithinAt
  nonzero := DirichletTwist.nonvanishing_point

def twistedPrimitiveMarks : UniversalCompletedLFamily where
  Object := PrimitiveDirichletFactor × ℝ
  nontrivialZero := fun P s => InCriticalStrip s ∧ twistedCompletion P.1 P.2 s = 0

theorem conductor_cover : ZeroCover twistedCharacters.marked twistedPrimitiveMarks := by
  intro T s hz
  change DirichletTwist at T
  change InCriticalStrip s ∧ T.value s = 0 at hz
  exact ⟨(T.primitive, T.shift), hz.1, (T.zero_iff hz.1).mp hz.2⟩

theorem primitive_cover : ZeroCover twistedPrimitiveMarks twistedCharacters.marked := by
  intro P s hz
  change PrimitiveDirichletFactor × ℝ at P
  change InCriticalStrip s ∧ twistedCompletion P.1 P.2 s = 0 at hz
  let T : DirichletTwist := ⟨P.1.modulus, P.1.nonzero, P.1.character, P.2⟩
  exact ⟨T, hz.1, (twistedCompletion_zero_iff P.1 P.2 hz.1).mp hz.2⟩

theorem twist_cover_iff (U : UniversalCompletedLFamily) :
    ZeroCover twistedCharacters.marked U ↔ ZeroCover twistedPrimitiveMarks U :=
  ⟨fun h => primitive_cover.trans h, fun h => conductor_cover.trans h⟩

/-- The factor supplying the witness may depend on the zero. Repetitions,
different shifts and further missing Euler factors are allowed. -/
theorem product_zero {f : ℂ → ℂ} {n : ℕ} (T : Fin n → DirichletTwist)
    (h : OmitsFactors f (fun s => ∏ i, (T i).value s))
    {s : ℂ} (hs : InCriticalStrip s) :
    f s = 0 ↔ ∃ i, twistedCompletion (T i).primitive (T i).shift s = 0 := by
  rw [h.zero_iff hs, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, ((T i).zero_iff hs).mp hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ _, ((T i).zero_iff hs).mpr hi⟩

/-- All vertical translates of the primitive family are available here.
No vertical closure of the target family is assumed. -/
theorem twisted_mark_iff {s : ℂ} (hs : InCriticalStrip s) :
    (∃ P, twistedPrimitiveMarks.nontrivialZero P s) ↔
      ∃ (d : PrimitiveDirichletFactor) (w : ℂ), d.value w = 0 ∧ w.re = s.re := by
  constructor
  · rintro ⟨P, hP⟩
    change PrimitiveDirichletFactor × ℝ at P
    change InCriticalStrip s ∧ twistedCompletion P.1 P.2 s = 0 at hP
    exact ⟨P.1, twistPoint P.2 s, (twistedCompletion_zero_iff _ _ hs).mp hP.2,
      by simp [twistPoint]⟩
  · rintro ⟨d, w, hw, hr⟩
    let t := w.im - s.im
    have he : twistPoint t s = w := by
      apply Complex.ext
      · simpa [twistPoint] using hr.symm
      · simp [twistPoint, t] <;> ring
    refine ⟨(d, t), hs, (twistedCompletion_zero_iff d t hs).mpr ?_⟩
    rw [he, hw]

/-- Given actual Grand images of the translated completions, only points
with no primitive Dirichlet zero on their vertical line remain. -/
theorem selected_cover_iff_outside
    (image : ZeroCover twistedPrimitiveMarks (grandMarked selectedFamilies.grand)) :
    ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand) ↔
      ∀ (L : selectedFamilies.hecke.Object) (s : ℂ),
        InCriticalStrip s → selectedFamilies.hecke.value L s = 0 →
        (∀ (d : PrimitiveDirichletFactor) (w : ℂ), d.value w = 0 → w.re ≠ s.re) →
        ∃ g, selectedFamilies.grand.nontrivialZero g s := by
  constructor
  · exact fun h L s hs hz _ => h L s ⟨hs, hz⟩
  · intro h L s hz
    change InCriticalStrip s ∧ selectedFamilies.hecke.value L s = 0 at hz
    by_cases hit : ∃ P, twistedPrimitiveMarks.nontrivialZero P s
    · obtain ⟨P, hP⟩ := hit
      exact image P s hP
    · exact h L s hz.1 hz.2 fun d w hw he =>
        hit ((twisted_mark_iff hz.1).mpr ⟨d, w, hw, he⟩)

#print axioms OmitsFactors.zero_iff
#print axioms twistedCompletion_entire
#print axioms twistedCompletion_zero_iff
#print axioms DirichletTwist.zero_iff
#print axioms twistedCharacters
#print axioms conductor_cover
#print axioms primitive_cover
#print axioms twist_cover_iff
#print axioms product_zero
#print axioms twisted_mark_iff
#print axioms selected_cover_iff_outside

end Secondgen.Admission.OddURH.WX01

end
