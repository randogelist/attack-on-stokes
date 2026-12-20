import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Cells
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06PoleList
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Sample
import Mathlib.NumberTheory.MulChar.Lemmas

/-!
# WX-06. Centering the twisted prime sums

The pole convention is for primitive characters, where only level one
has the pole at one. The sums start at two, so this pole contributes
the number of integers in [2, X]. Conjugation preserves that correction.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open LanglandsAssembly LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped ComplexConjugate

def characterPoles (q : ℕ) : PoleList where
  size := if q = 1 then 1 else 0
  loc := fun _ => 1
  bound := fun _ => by simp

theorem characterPoles_row (q n : ℕ) (hn : 2 ≤ n) :
    (characterPoles q).row n = if q = 1 then 1 else 0 := by
  have hne : n ≠ 1 := by omega
  have hp : PoleList.poleRow 1 n = 1 := by
    simp [PoleList.poleRow, PoleList.powerRow, LSeries.delta, hne]
  change (∑ _i : Fin (if q = 1 then 1 else 0), PoleList.poleRow 1) n = _
  rw [Finset.sum_apply]
  by_cases hq : q = 1 <;> simp [hq, hp]

theorem characterPoles_mainTerm (q X : ℕ) :
    (characterPoles q).mainTerm X = if q = 1 then ((X - 1 : ℕ) : ℂ) else 0 := by
  cases X with
  | zero => simp [PoleList.main_zero]
  | succ X =>
    induction X with
    | zero => simp [PoleList.main_one]
    | succ X ih =>
      have step := (characterPoles q).main_step (X + 1)
      rw [characterPoles_row q (X + 1 + 1) (by omega)] at step
      rw [sub_eq_iff_eq_add.mp step, ih]
      by_cases hq : q = 1 <;> simp [hq] <;> ring

def characterError {q : ℕ} (χ : DirichletCharacter ℂ q) (X : ℕ) : ℂ :=
  (∑ n ∈ Finset.Icc 2 X, twistCoeff χ n) - (characterPoles q).mainTerm X

theorem characterError_zero {q : ℕ} (χ : DirichletCharacter ℂ q) :
    characterError χ 0 = 0 := by
  have empty : Finset.Icc 2 (0 : ℕ) = ∅ := Finset.Icc_eq_empty_of_lt (by norm_num)
  simp [characterError, empty, PoleList.main_zero]

theorem centeredPrime_eq_characterError (S : AutomorphicData) (d : S.Datum)
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hcoeff : ∀ n : ℕ, 2 ≤ n → S.vonMangoldt d n = twistCoeff χ n) :
    centeredPrime S d (characterPoles q).mainTerm = characterError χ := by
  funext X
  unfold centeredPrime characterError
  refine congrArg (fun z : ℂ => z - (characterPoles q).mainTerm X) ?_
  exact Finset.sum_congr rfl fun n hn => hcoeff n (Finset.mem_Icc.mp hn).1

theorem characterError_conj {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ∀ n, characterError (star χ) n = conj (characterError χ n) := by
  intro n
  have hm : conj ((characterPoles q).mainTerm n) = (characterPoles q).mainTerm n := by
    rw [characterPoles_mainTerm]
    split <;> simp
  unfold characterError
  rw [map_sub, map_sum, hm]
  refine congrArg (fun z : ℂ => z - (characterPoles q).mainTerm n) ?_
  refine Finset.sum_congr rfl ?_
  intro k _
  simp only [twistCoeff, map_mul, Complex.conj_ofReal, MulChar.star_apply, Complex.star_def]

theorem characterError_real {q : ℕ} (χ : DirichletCharacter ℂ q) (hχ : star χ = χ) :
    ∀ n, (characterError χ n).im = 0 := by
  intro n
  apply Complex.conj_eq_iff_im.mp
  rw [← characterError_conj χ n, hχ]

#print axioms characterPoles_row
#print axioms characterPoles_mainTerm
#print axioms characterError_zero
#print axioms centeredPrime_eq_characterError
#print axioms characterError_conj
#print axioms characterError_real

end Secondgen.Admission.OddURH.WX06

end
