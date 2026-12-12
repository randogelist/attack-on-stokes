import BKQRH_OZI.Spine.VaughanCoefficients
import BKQRH_OZI.Spine.VaughanTail

/-!
Explicit bilinear sums for the two long terms of Vaughan's identity.
Every sum is normalized by X. The coefficient bounds alone do not prove
cancellation of the oscillatory sums.
-/

noncomputable section
namespace BKQ
open ArithmeticFunction hiding log id
open scoped ArithmeticFunction
set_option autoImplicit false

/-- Positive lattice points under the hyperbola, with the boundary included. -/
def factorPairs (X : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 0 X).biUnion Nat.divisorsAntidiagonal

theorem mem_factorPairs {X : ℕ} {p : ℕ × ℕ} :
    p ∈ factorPairs X ↔ 0 < p.1 * p.2 ∧ p.1 * p.2 ≤ X := by
  simp only [factorPairs, Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨n, hn, he, hne⟩
    rw [he]
    exact ⟨Nat.pos_of_ne_zero hne, hn.2⟩
  · rintro ⟨hp, hX⟩
    exact ⟨_, ⟨Nat.zero_le _, hX⟩, rfl, hp.ne'⟩

def bilinearTwist (Q : Polynomial ℝ) (X : ℕ) (s : Finset (ℕ × ℕ))
    (a b : ℕ → ℝ) : ℂ :=
  (∑ p ∈ s, ((a p.1 * b p.2 : ℝ) : ℂ) * phaseChar 1 (Q.eval ((p.1 * p.2 : ℕ) : ℝ))) /
    (X : ℂ)

theorem twistMap_mul (Q : Polynomial ℝ) (X : ℕ) (a b : ArithmeticFunction ℝ) :
    twistMap Q X (a * b) = bilinearTwist Q X (factorPairs X) a b := by
  change (∑ n ∈ Finset.Icc 0 X, ((a * b) n : ℂ) * phaseChar 1 (Q.eval (n : ℝ))) /
    (X : ℂ) = _
  unfold bilinearTwist factorPairs
  rw [Finset.sum_biUnion]
  · congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ArithmeticFunction.mul_apply, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
  · intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun p hi hj => hij ?_
    exact (Nat.mem_divisorsAntidiagonal.mp hi).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hj).1

theorem restrict_bilinearTwist (Q : Polynomial ℝ) (X : ℕ)
    (a b : ℕ → ℝ) (P : ℕ × ℕ → Prop) [DecidablePred P]
    (hs : ∀ p ∈ factorPairs X, ¬ P p → a p.1 * b p.2 = 0) :
    bilinearTwist Q X (factorPairs X) a b =
      bilinearTwist Q X ((factorPairs X).filter P) a b := by
  unfold bilinearTwist
  congr 1
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp h => ?_
  rw [hs p hp (fun hP => h (Finset.mem_filter.mpr ⟨hp, hP⟩)), Complex.ofReal_zero, zero_mul]

theorem vaughanI_expansion (Q : Polynomial ℝ) (X U V : ℕ) :
    let A := arithCut U (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let C := A * arithCut V Λ
    vaughanI Q X U V =
      bilinearTwist Q X ((factorPairs X).filter fun p => p.1 ≤ U) A (fun n => Real.log n) -
      bilinearTwist Q X ((factorPairs X).filter fun p => p.1 ≤ U * V) C (fun _ => 1) := by
  intro A C
  have he : A * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * arithCut V Λ =
      C * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) := mul_right_comm _ _ _
  change twistMap Q X (A * ArithmeticFunction.log) -
    twistMap Q X (A * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) * arithCut V Λ) = _
  rw [he, twistMap_mul, twistMap_mul]
  congr 1
  · exact restrict_bilinearTwist Q X A (fun n => Real.log n) (fun p => p.1 ≤ U)
      (fun p _ hn => mul_eq_zero_of_left (cutMoebius_zero U p.1 (lt_of_not_ge hn)) _)
  · have hz : bilinearTwist Q X (factorPairs X) C
          (ArithmeticFunction.zeta : ArithmeticFunction ℝ) =
        bilinearTwist Q X (factorPairs X) C (fun _ => 1) := by
      unfold bilinearTwist
      congr 1
      refine Finset.sum_congr rfl fun p hp => ?_
      have hn := right_ne_zero_of_mul (mem_factorPairs.mp hp).1.ne'
      rw [natCoe_apply, zeta_apply_ne hn, Nat.cast_one]
    rw [hz]
    exact restrict_bilinearTwist Q X C (fun _ => 1) (fun p => p.1 ≤ U * V)
      (fun p _ hn => mul_eq_zero_of_left (cutConvolution_zero U V p.1 (lt_of_not_ge hn)) _)

theorem vaughanII_expansion (Q : Polynomial ℝ) (X U V : ℕ) :
    let M := (ArithmeticFunction.moebius : ArithmeticFunction ℝ)
    let a := (M - arithCut U M) * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
    let b := Λ - arithCut V Λ
    vaughanII Q X U V =
      bilinearTwist Q X ((factorPairs X).filter fun p => U < p.1 ∧ V < p.2) a b := by
  intro M a b
  change twistMap Q X (a * b) = _
  rw [twistMap_mul]
  apply restrict_bilinearTwist
  intro p _ hn
  by_cases hu : p.1 ≤ U
  · exact mul_eq_zero_of_left (vaughanMoebius_zero U p.1 hu) _
  · have hv : p.2 ≤ V := le_of_not_gt (fun h => hn ⟨lt_of_not_ge hu, h⟩)
    exact mul_eq_zero_of_right _ (vaughanMangoldt_zero V p.2 hv)

end BKQ
end
