import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO04Hecke.main

/-!
# R03. A degree-one model for all imaginary translates over the rationals

The sole base label represents ℚ. Only degree one has objects, and these
are primitive Dirichlet characters with arbitrary real translations.
Imprimitive inputs enter through explicit Euler deletions.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.R03

open LanglandsAssembly TheEndOfRH Infrastructure

/-- Translating s to s + it multiplies the coefficient of q^(-s) by q^(-it). -/
def translatedCoeff (t : ℝ) (q : ℕ) (α : ℂ) : ℂ :=
  α * (q : ℂ) ^ (-((t : ℂ) * Complex.I))

theorem translatedCoeff_norm (t : ℝ) {q : ℕ} (hq : 1 < q) (α : ℂ) :
    ‖translatedCoeff t q α‖ = ‖α‖ := by
  have hp : (0 : ℝ) < q := by exact_mod_cast (zero_lt_one.trans hq)
  rw [translatedCoeff, norm_mul, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hp]
  simp

theorem translatedCoeff_power (t : ℝ) {q : ℕ} (hq : 1 < q) (α s : ℂ) :
    α * (q : ℂ) ^ (-WX01.twistPoint t s) =
      translatedCoeff t q α * (q : ℂ) ^ (-s) := by
  have hn : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  have he : -WX01.twistPoint t s = -((t : ℂ) * Complex.I) + (-s) := by
    unfold WX01.twistPoint
    ring
  rw [he, Complex.cpow_add _ _ hn, translatedCoeff, mul_assoc]

/-- Every deletion is transported with its own local phase. -/
theorem translate_omissions {f V : ℂ → ℂ} (h : WX01.OmitsFactors f V) (t : ℝ) :
    WX01.OmitsFactors (fun s => f (WX01.twistPoint t s))
      (fun s => V (WX01.twistPoint t s)) := by
  obtain ⟨S, q, α, hb, he⟩ := h
  refine ⟨S, q, fun i => translatedCoeff t (q i) (α i), ?_, ?_⟩
  · intro i hi
    obtain ⟨hq, ha⟩ := hb i hi
    exact ⟨hq, (translatedCoeff_norm t hq (α i)).trans_le ha⟩
  · intro s hs
    refine (he _ (WX01.twistPoint_strip t hs)).trans ?_
    refine congrArg (fun z : ℂ => V (WX01.twistPoint t s) * z) ?_
    apply Finset.prod_congr rfl
    intro i hi
    exact congrArg (fun z : ℂ => 1 - z) (translatedCoeff_power t (hb i hi).1 (α i) s)

/-- The witness is the actual primitive character at the original conductor. -/
theorem primitive_twist_model (T : WX01.DirichletTwist) :
    WX01.OmitsFactors T.value (fun s => T.primitive.value (WX01.twistPoint T.shift s)) := by
  let _ : NeZero T.modulus := T.nonzero
  let χ := T.character
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have h : WX01.OmitsFactors χ.LFunction T.primitive.value := by
    refine ⟨T.modulus.primeFactors, id, fun p => ψ p, fun p hp => ?_, fun s hs => ?_⟩
    · exact ⟨(Nat.prime_of_mem_primeFactors hp).one_lt, ψ.norm_le_one p⟩
    · have he := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
        χ.primitiveCharacter (s := s) (.inr (strip_avoids_pole hs))
      rw [χ.changeLevel_primitiveCharacter] at he
      exact he
  exact translate_omissions h T.shift

/-- This model indexes exactly the primitive twists in degree one. -/
def translated : GrandRHArithmeticSkeleton.AutomorphicUniverse where
  NumberField := Unit
  Cuspidal := fun _ n => {_P : PrimitiveDirichletFactor × ℝ // n = 1}
  standardL := fun _ _ P s => P.val.1.value (WX01.twistPoint P.val.2 s)

theorem translated_degree {k : translated.NumberField} {n : ℕ}
    (P : translated.Cuspidal k n) : n = 1 := by
  change {P : PrimitiveDirichletFactor × ℝ // n = 1} at P
  exact P.property

theorem translated_grand : GrandRHArithmeticSkeleton.GRAND_RH_on translated := by
  intro k n _ P s h0 h1 hz
  change {P : PrimitiveDirichletFactor × ℝ // n = 1} at P
  change P.val.1.value (WX01.twistPoint P.val.2 s) = 0 at hz
  have hs : InCriticalStrip s := ⟨h0, h1⟩
  have line := literal_dirichlet_line P.val.1 (WX01.twistPoint P.val.2 s)
    ⟨WX01.twistPoint_strip P.val.2 hs, hz⟩
  simpa [WX01.twistPoint] using line

theorem translated_gl1 : O04.GL1_GRH translated :=
  O04.gl1_of_grand translated_grand

theorem translated_model : O04.GL1Model WX01.twistedCharacters translated := by
  intro T
  change WX01.DirichletTwist at T
  exact ⟨(), ⟨(T.primitive, T.shift), rfl⟩, primitive_twist_model T⟩

theorem translated_sector (G : LanglandsFamily) : Sector WX01.twistedCharacters G :=
  O04.sector_of_gl1 translated_model translated_gl1

end Secondgen.Admission.OddURH.R03

end
