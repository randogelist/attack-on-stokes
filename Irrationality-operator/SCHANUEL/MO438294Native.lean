import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic
import LeanPaper.ExternalPi.PiTranscendental

/-!
Native MO-438294 receiver by relative Kähler discrepancy.
No Schanuel statement, axiom, or OpenAI proof is imported.
The separate remaining obligation is nonvanishing of the relative
logarithmic differential at the actual numerical phase.
π transcendence donor: Trevor Morris, shakatol/LeanPaper/ExternalPi.
-/
noncomputable section
namespace MO438294Native

open KaehlerDifferential

abbrev PiBase := ↥(IntermediateField.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ))

def phase (d : ℕ) : ℂ := (Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ)
def value (d : ℕ) : ℂ := Complex.exp (phase d)

theorem pi_mem_base :
    (Real.pi : ℂ) ∈ IntermediateField.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ) :=
  IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)

theorem pi_transcendental : Transcendental ℚ (Real.pi : ℂ) :=
  (transcendental_algebraMap_iff (R := ℚ)
    (algebraMap ℝ ℂ).injective).2
    LeanFormalizations.Transcendence.transcendental_pi_axiomClean

/-- All characteristic-zero field derivations kill algebraic elements. -/
theorem derivation_kills_algebraic {K M : Type*} [Field K] [CharZero K]
    [Algebra K ℂ] [AddCommGroup M] [Module ℂ M] [Module K M] [IsScalarTower K ℂ M]
    (δ : Derivation K ℂ M) {x : ℂ} (hx : IsAlgebraic K x) :
    δ x = 0 := by
  have hp := (minpoly.irreducible hx.isIntegral).separable
  have hn := hp.aeval_derivative_ne_zero (minpoly.aeval K x)
  have he := δ.map_aeval (minpoly K x) x
  rw [minpoly.aeval, map_zero] at he
  exact (smul_eq_zero.mp he.symm).resolve_left hn

theorem phase_algebraic_over_pi (d : ℕ) : IsAlgebraic PiBase (phase d) := by
  have hp : IsAlgebraic PiBase (Real.pi : ℂ) :=
    isAlgebraic_algebraMap (R := PiBase) (A := ℂ) ⟨_, pi_mem_base⟩
  have hi : IsAlgebraic PiBase Complex.I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact (isAlgebraic_one (R := PiBase) (A := ℂ)).neg
  have hs : IsAlgebraic PiBase (Real.sqrt d : ℂ) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    have hsq : (Real.sqrt d : ℂ) ^ 2 = (d : ℂ) := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)
    rw [hsq]
    exact isAlgebraic_natCast d
  exact (hp.mul hi).mul hs

theorem phase_relative_D_zero (d : ℕ) :
    D PiBase ℂ (phase d) = 0 :=
  derivation_kills_algebraic (D PiBase ℂ) (phase_algebraic_over_pi d)

def relativeDiscrepancy (d : ℕ) : KaehlerDifferential PiBase ℂ :=
  D PiBase ℂ (phase d) - (value d)⁻¹ • D PiBase ℂ (value d)

theorem relative_discrepancy_exact (d : ℕ) :
    relativeDiscrepancy d = -((value d)⁻¹ • D PiBase ℂ (value d)) := by
  simp [relativeDiscrepancy, phase_relative_D_zero]

theorem relative_discrepancy_ne_zero_iff (d : ℕ) :
    relativeDiscrepancy d ≠ 0 ↔ D PiBase ℂ (value d) ≠ 0 := by
  rw [relative_discrepancy_exact, neg_ne_zero]
  have h : (value d)⁻¹ ≠ 0 := inv_ne_zero (Complex.exp_ne_zero _)
  simp [smul_eq_zero, h]

theorem transcendental_of_relative_discrepancy (d : ℕ)
    (h : relativeDiscrepancy d ≠ 0) : Transcendental PiBase (value d) := by
  intro ha
  exact (relative_discrepancy_ne_zero_iff d).mp h
    (derivation_kills_algebraic (D PiBase ℂ) ha)

/-- Two-generator independence from a one-field transcendental element.
The first coordinate is supplied by the actual certified π theorem. -/
theorem independent_from_relative_transcendence {w : ℂ}
    (hw : Transcendental PiBase w) :
    AlgebraicIndependent ℚ ![(Real.pi : ℂ), w] := by
  let x : Unit → ℂ := fun _ => Real.pi
  let y : Unit → ℂ := fun _ => w
  have hx : AlgebraicIndependent ℚ x :=
    (algebraicIndependent_singleton_iff ()).mpr pi_transcendental
  have hy : AlgebraicIndependent PiBase y :=
    (algebraicIndependent_singleton_iff ()).mpr hw
  have hsub : Set.range x ⊆ Set.range (algebraMap PiBase ℂ) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨_, pi_mem_base⟩, rfl⟩
  have hxy := hx.sumElim_of_tower (S := PiBase) hsub hy
  let f : Fin 2 → Unit ⊕ Unit := ![Sum.inr (), Sum.inl ()]
  have hf : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hh := hxy.comp f hf
  have he : (Sum.elim y x) ∘ f = ![(Real.pi : ℂ), w] := by
    funext j
    fin_cases j <;> rfl
  rwa [he] at hh

/-- All the arithmetic content of the exact public endpoint follows from
one concrete relative discrepancy nonvanishing; no universal
Schanuel proposition is used. -/
theorem MO_438294_from_relative_discrepancy (d : ℕ)
    (h : relativeDiscrepancy d ≠ 0) :
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))] :=
  independent_from_relative_transcendence (transcendental_of_relative_discrepancy d h)

/-- The only remaining numerical nonvanishing obligation of this route. -/
def OpenRelativeNonvanishing : Prop :=
  ∀ d : ℕ, 2 ≤ d → Squarefree d → relativeDiscrepancy d ≠ 0

theorem MO_438294_native_receiver (h : OpenRelativeNonvanishing) :
    ∀ d : ℕ, 2 ≤ d → Squarefree d →
    AlgebraicIndependent ℚ
      ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))] :=
  fun d hd hs => MO_438294_from_relative_discrepancy d (h d hd hs)

#print axioms pi_transcendental
#print axioms derivation_kills_algebraic
#print axioms phase_relative_D_zero
#print axioms relative_discrepancy_exact
#print axioms MO_438294_native_receiver

end MO438294Native
