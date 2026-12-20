import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06EvenProduct
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Continuous

/-!
# WX-06. One-test inputs for the actual right-image transfer

The literal character case uses one CellMatch on the character itself
and no comparison at its arithmetic conjugate.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology
open MeasureTheory LanglandsAssembly.AHVRPNTSharpCutoff
open LanglandsAssembly.GrandRHPoleRegularization
open scoped CompactlySupported

variable {S : AutomorphicData} {I : Set S.Datum} {d : S.Datum}

def EvenPoleTest (S : AutomorphicData) (d : S.Datum) : Prop :=
  ∃ B : PoleList, PoleGerm S d B ∧ LocalLogLaw S d ∧ EvenTest (polarError S d B)

theorem EvenPoleTest.disk_nonzero (h : EvenPoleTest S d) (C : CayleyHolomorphicContinuation S)
    (hi : InitialSeries S d) : ∀ w : ℂ, ‖w‖ < 1 → C.regularized d w ≠ 0 := by
  obtain ⟨B, hp, law, test⟩ := h
  exact hp.nonzero_of_even law C hi test

theorem imageEstimate_of_even_poles (P : PrimeCayleyContinuationInputs S)
    (h : ∀ d ∈ residualImage S I, EvenPoleTest S d) : ImageEstimate S I :=
  fun d hd => (sparseEnergy_iff_disk_nonzero P d).mpr
    ((h d hd).disk_nonzero P.continuation (initialSeries_of_inputs P d))

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} {f : TestFunction}

theorem CharacterModel.initial (h : CharacterModel S d χ) : InitialSeries S d := by
  unfold InitialSeries
  filter_upwards [cayley_re_near_center] with w hw
  have hc : LSeriesSummable (twistCoeff χ) (primeCayley w) :=
    χ.LSeriesSummable_twist_vonMangoldt (s := primeCayley w) (by linarith)
  refine (LSeriesSummable_congr (primeCayley w) (f := primeRow S d)
    (g := twistCoeff χ) ?_).mpr hc
  intro n hn
  by_cases h2 : 2 ≤ n
  · rw [primeRow, if_pos h2, h.coeff n h2]
  · have h1 : n = 1 := by omega
    subst n
    simp [primeRow, twistCoeff, ArithmeticFunction.vonMangoldt_apply_one]

theorem CharacterModel.evenTest (h : CharacterModel S d χ)
    (test : Small (evenReading (characterError χ))) : EvenPoleTest S d := by
  refine ⟨characterPoles q, h.poles, localLogLaw_of_LFunction S d χ h.coeff h.standard, ?_⟩
  unfold polarError
  rw [centeredPrime_eq_characterError S d χ h.coeff]
  exact test

theorem CharacterModel.nonzero_of_single_cell (h : CharacterModel S d χ)
    (C : CayleyHolomorphicContinuation S)
    (cell : CellMatch χ f (evenReading (characterError χ)))
    (reconstruct : SharpReconstruction χ) :
    ∀ w : ℂ, ‖w‖ < 1 → C.regularized d w ≠ 0 :=
  (h.evenTest (cell.small reconstruct)).disk_nonzero C h.initial

def LiteralEven (S : AutomorphicData) (d : S.Datum) (f : TestFunction) : Prop :=
  ∃ (q : ℕ) (_hq : NeZero q) (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive ∧ @CharacterModel S d q _hq χ ∧ CellMatch χ f (evenReading (characterError χ))

theorem LiteralEven.disk_nonzero (h : LiteralEven S d f)
    (C : CayleyHolomorphicContinuation S) (cx : AHVRPNT_UNCONDITIONAL) :
    ∀ w : ℂ, ‖w‖ < 1 → C.regularized d w ≠ 0 := by
  obtain ⟨q, hq, χ, hp, model, cell⟩ := h
  let _ : NeZero q := hq
  exact model.nonzero_of_single_cell C cell (cx q χ hp)

end Secondgen.Admission.OddURH.WX06

end
