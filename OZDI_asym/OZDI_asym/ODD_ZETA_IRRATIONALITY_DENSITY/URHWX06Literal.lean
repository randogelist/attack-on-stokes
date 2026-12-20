import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06CharacterSums
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06PolarImage

/-!
# WX-06. Primitive character data and the common positive probe

The coefficients, the standard L-function germ and the actual pole
factor are checked separately. For a self-conjugate character the
second scalar input follows from the first one.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology
open MeasureTheory LanglandsAssembly.AHVRPNTSharpCutoff
open scoped CompactlySupported

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    {S : AutomorphicData} {d : S.Datum} {f : TestFunction}

omit [NeZero q] in
theorem primitive_star (h : χ.IsPrimitive) : (star χ).IsPrimitive := by
  rw [MulChar.star_eq_inv, DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
  exact h

theorem character_factor (q : ℕ) (s : ℂ) :
    (characterPoles q).factor s = if q = 1 then s-1 else 1 := by
  change (∏ _i : Fin (if q = 1 then 1 else 0), (s-1)) = _
  by_cases h : q = 1 <;> simp [h]

structure CharacterModel (S : AutomorphicData) (d : S.Datum)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : Prop where
  coeff : ∀ n : ℕ, 2 ≤ n → S.vonMangoldt d n = twistCoeff χ n
  standard : S.standardL d =ᶠ[𝓝 (3:ℂ)] χ.LFunction
  poles : PoleGerm S d (characterPoles q)

theorem CharacterModel.of_exact_factor
    (coeff : ∀ n : ℕ, 2 ≤ n → S.vonMangoldt d n = twistCoeff χ n)
    (standard : S.standardL d =ᶠ[𝓝 (3:ℂ)] χ.LFunction)
    (pole : S.poleFactor d =ᶠ[𝓝 (3:ℂ)] fun s => if q = 1 then s-1 else 1) :
    CharacterModel S d χ := by
  refine ⟨coeff, standard, PoleGerm.of_factor ?_⟩
  filter_upwards [pole] with s hs
  rw [character_factor]
  exact hs

theorem CharacterModel.of_readings (h : CharacterModel S d χ)
    (test : TwoReadings (characterError χ)) : FinitePoleTest S d := by
  refine ⟨characterPoles q, h.poles, localLogLaw_of_LFunction S d χ h.coeff h.standard, ?_⟩
  unfold polarError
  rw [centeredPrime_eq_characterError S d χ h.coeff]
  exact test

def PlusCell {q : ℕ} (χ : DirichletCharacter ℂ q) (f : TestFunction) : Prop :=
  CellMatch χ f (plusReading (characterError χ))

theorem character_pair_of_cells (hp : χ.IsPrimitive)
    (h : PlusCell χ f) (hc : PlusCell (star χ) f) :
    CharacterPair (characterError χ) := by
  unfold PlusCell at h hc
  exact ⟨h.span hp, Or.inr ⟨characterError (star χ), characterError_conj χ,
    hc.span (primitive_star hp)⟩⟩

theorem CharacterModel.of_sharp (h : CharacterModel S d χ)
    (cell : PlusCell χ f) (dual : PlusCell (star χ) f)
    (reconstruct : SharpReconstruction χ) (conjugate : SharpReconstruction (star χ)) :
    FinitePoleTest S d := by
  unfold PlusCell at cell dual
  apply h.of_readings
  refine ⟨cell.small reconstruct, ?_⟩
  rw [← conjugate_reading (characterError_conj χ)]
  exact dual.small conjugate

theorem CharacterModel.of_real_sharp (h : CharacterModel S d χ)
    (real : star χ = χ) (cell : PlusCell χ f) (reconstruct : SharpReconstruction χ) :
    FinitePoleTest S d :=
  h.of_sharp cell (by simpa only [real] using cell) reconstruct
    (by simpa only [real] using reconstruct)

/-- The same compact test is used on both members. No estimates about
a character are inferred from the name of the Grand datum. -/
def LiteralTest (S : AutomorphicData) (d : S.Datum) (f : TestFunction) : Prop :=
  ∃ (q : ℕ) (_hq : NeZero q) (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive ∧ @CharacterModel S d q _hq χ ∧ PlusCell χ f ∧ PlusCell (star χ) f

theorem LiteralTest.finitePoleTest (h : LiteralTest S d f)
    (cx : AHVRPNT_UNCONDITIONAL) : FinitePoleTest S d := by
  obtain ⟨q, hq, χ, hp, model, cell, dual⟩ := h
  let _ : NeZero q := hq
  exact model.of_readings ((character_pair_of_cells hp cell dual).readings cx)

/-- A different branch can be used on each residual datum. -/
theorem polarImage_of_mixed {I : Set S.Datum} (cx : AHVRPNT_UNCONDITIONAL)
    (h : ∀ d ∈ residualImage S I, FinitePoleTest S d ∨ LiteralTest S d f) :
    PolarImage S I := by
  intro d hd
  exact (h d hd).elim id (fun c => c.finitePoleTest cx)

end Secondgen.Admission.OddURH.WX06

end
