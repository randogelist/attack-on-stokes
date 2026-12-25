import SCHANUEL.MO438294Bezout
import SCHANUEL.MO438294Native
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-!
Numerical specialization of the native exponential tangent admission
receiver. The only open statement is relation preservation at the actual
quadratic exponential pair. No Schanuel input, Gelfond–Schneider input,
or externally proven target is imported.
-/
namespace MO438294Numeric
noncomputable section

open Polynomial

abbrev AlgNums := ↥(algebraicClosure ℚ ℂ)

/-- Pack two multivariate variables into nested polynomials. Variable
0 is the outer Y and variable 1 the inner X. -/
def pack (K : Type*) [Field K] :
    MvPolynomial (Fin 2) K →ₐ[K] Polynomial (Polynomial K) :=
  (Polynomial.mapAlgHom (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toAlgHom).comp
    (MvPolynomial.finSuccEquiv K 1).toAlgHom

theorem pack_injective (K : Type*) [Field K] : Function.Injective (pack K) := by
  intro p q h
  apply (MvPolynomial.finSuccEquiv K 1).injective
  apply Polynomial.map_injective (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom
    (MvPolynomial.uniqueAlgEquiv K (Fin 1)).injective
  exact h

theorem pack_surjective (K : Type*) [Field K] : Function.Surjective (pack K) := by
  let e := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  let e2 := MvPolynomial.finSuccEquiv K 1
  intro P
  refine ⟨e2.symm (P.map e.symm.toRingHom), ?_⟩
  change (e2 (e2.symm (P.map e.symm.toRingHom))).map e.toRingHom = P
  rw [e2.apply_symm_apply, Polynomial.map_map]
  have hc : e.toRingHom.comp e.symm.toRingHom = RingHom.id (Polynomial K) := by
    apply RingHom.ext
    intro x
    exact e.apply_symm_apply x
  rw [hc, Polynomial.map_id]

@[simp] theorem pack_C (K : Type*) [Field K] (c : K) :
    pack K (MvPolynomial.C c) = Polynomial.C (Polynomial.C c) :=
  (pack K).commutes c

@[simp] theorem pack_X0 (K : Type*) [Field K] :
    pack K (MvPolynomial.X (0 : Fin 2)) = Polynomial.X := by
  simp [pack, MvPolynomial.finSuccEquiv_X_zero, Polynomial.coe_mapAlgHom]

@[simp] theorem pack_X1 (K : Type*) [Field K] :
    pack K (MvPolynomial.X (1 : Fin 2)) = Polynomial.C Polynomial.X := by
  change ((MvPolynomial.finSuccEquiv K 1)
    (MvPolynomial.X (Fin.succ (0 : Fin 1)))).map
      (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingHom = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

/-- Equality of the actual two polynomial evaluation maps. -/
theorem nested_eval_comp_pack {K L : Type*} [Field K] [Field L]
    [Algebra K L] (x y : L) :
    (Polynomial.eval₂RingHom (Polynomial.aeval (R := K) x).toRingHom y).comp
      (pack K).toRingHom = (MvPolynomial.aeval (R := K) ![y,x]).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [Polynomial.aeval_def]
  · intro i
    fin_cases i <;> simp [Polynomial.aeval_def]

theorem nested_injective_iff_independent {K L : Type*} [Field K] [Field L]
    [Algebra K L] (x y : L) :
    Function.Injective (Polynomial.eval₂RingHom (Polynomial.aeval (R := K) x).toRingHom y)
      ↔ AlgebraicIndependent K ![y,x] := by
  have hc := nested_eval_comp_pack (K := K) x y
  constructor
  · intro h
    change Function.Injective (MvPolynomial.aeval (R := K) ![y,x]).toRingHom
    rw [← hc]
    exact h.comp (pack_injective K)
  · intro h
    intro P Q hpq
    obtain ⟨p,rfl⟩ := pack_surjective K P
    obtain ⟨q,rfl⟩ := pack_surjective K Q
    have he : (MvPolynomial.aeval (R := K) ![y,x]) p =
        (MvPolynomial.aeval (R := K) ![y,x]) q := by
      calc
        (MvPolynomial.aeval (R := K) ![y,x]) p =
            (Polynomial.eval₂RingHom (Polynomial.aeval (R := K) x).toRingHom y)
              (pack K p) := (RingHom.congr_fun hc p).symm
        _ = (Polynomial.eval₂RingHom (Polynomial.aeval (R := K) x).toRingHom y)
              (pack K q) := hpq
        _ = (MvPolynomial.aeval (R := K) ![y,x]) q := RingHom.congr_fun hc q
    exact congrArg (pack K) (h he)

theorem swap_independent {K L : Type*} [Field K] [Field L] [Algebra K L]
    {x y : L} (h : AlgebraicIndependent K ![x,y]) :
    AlgebraicIndependent K ![y,x] := by
  have hh := h.comp (Equiv.swap (0 : Fin 2) 1) (Equiv.swap (0 : Fin 2) 1).injective
  have he : ![x,y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y,x] := by
    funext j
    fin_cases j <;> simp
  rwa [he] at hh

/-- Algebraic phase scale corresponding to first coordinate π, i.e.
w = exp(π α). It equals the previous θ-normalization after scaling. -/
def alpha (d : ℕ) : AlgNums :=
  ⟨Complex.I * (Real.sqrt d : ℂ), (mem_algebraicClosure_iff).mpr (by
    have hi : IsAlgebraic ℚ Complex.I := by
      apply IsAlgebraic.of_pow (n := 2) (by decide)
      rw [Complex.I_sq]
      exact (isAlgebraic_one (R := ℚ) (A := ℂ)).neg
    have hs : IsAlgebraic ℚ (Real.sqrt d : ℂ) := by
      apply IsAlgebraic.of_pow (n := 2) (by decide)
      have hsq : (Real.sqrt d : ℂ)^2 = (d : ℂ) := by
        exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ d by positivity)
      rw [hsq]
      exact isAlgebraic_natCast d
    exact hi.mul hs)⟩

theorem alpha_ne_zero (d : ℕ) (hd : 2 ≤ d) : alpha d ≠ 0 := by
  intro h
  have he := congrArg (fun z : AlgNums => (z : ℂ)) h
  change Complex.I * (Real.sqrt d : ℂ) = 0 at he
  have hpos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.2 (by
    exact_mod_cast (show 0 < d by omega))
  have hs : (Real.sqrt d : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hpos)
  exact (mul_ne_zero Complex.I_ne_zero hs) he

theorem pi_transcendental_algNums : Transcendental AlgNums (Real.pi : ℂ) := by
  have h : AlgebraicIndependent ℚ ![(Real.pi : ℂ)] :=
    algebraicIndependent_iff_transcendental.2 MO438294Native.pi_transcendental
  exact algebraicIndependent_iff_transcendental.1 h.algebraicClosure

abbrev evalPi : Polynomial AlgNums →+* ℂ :=
  (Polynomial.aeval (R := AlgNums) (Real.pi : ℂ)).toRingHom

theorem evalPi_injective : Function.Injective evalPi :=
  transcendental_iff_injective.mp pi_transcendental_algNums

/-- The only open mathematical assertion in this numerical route. -/
def NumericalAdmission (d : ℕ) : Prop :=
  ∀ P : Polynomial (Polynomial AlgNums),
    P.eval₂ evalPi (MO438294Native.value d) = 0 →
    (MO438294Tangent.expTangent (alpha d) P).eval₂ evalPi
      (MO438294Native.value d) = 0

/-- Exact public statement iff arithmetic tangent admission at its
actual point. No numerical admission is assumed. -/
theorem native_tangent_iff (d : ℕ) (hd : 2 ≤ d) :
    NumericalAdmission d ↔
      AlgebraicIndependent ℚ ![(Real.pi : ℂ), MO438294Native.value d] := by
  have hw : MO438294Native.value d ≠ 0 := Complex.exp_ne_zero _
  rw [NumericalAdmission,
    MO438294Tangent.admission_iff_injective evalPi evalPi_injective hw (alpha_ne_zero d hd)]
  change Function.Injective (Polynomial.eval₂RingHom
    (Polynomial.aeval (R := AlgNums) (Real.pi : ℂ)).toRingHom
    (MO438294Native.value d)) ↔ _
  rw [nested_injective_iff_independent]
  constructor
  · intro h
    exact (swap_independent h).restrictScalars (algebraMap ℚ AlgNums).injective
  · intro h
    exact swap_independent h.algebraicClosure

theorem MO_438294_from_native_tangent
    (h : ∀ d : ℕ, 2 ≤ d → Squarefree d → NumericalAdmission d) :
    ∀ d : ℕ, 2 ≤ d → Squarefree d →
      AlgebraicIndependent ℚ
        ![(Real.pi : ℂ), Complex.exp ((Real.pi : ℂ) * Complex.I * (Real.sqrt d : ℂ))] :=
  fun d hd hs => (native_tangent_iff d hd).mp (h d hd hs)

#print axioms pack_injective
#print axioms pack_surjective
#print axioms nested_injective_iff_independent
#print axioms pi_transcendental_algNums
#print axioms native_tangent_iff
#print axioms MO_438294_from_native_tangent

end
end MO438294Numeric
