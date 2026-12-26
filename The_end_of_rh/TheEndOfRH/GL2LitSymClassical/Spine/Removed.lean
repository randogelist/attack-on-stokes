import TheEndOfRH.GL2LitSymClassical.Spine.RSAssembly

/-! Reconstruction of r3 Comparison from a signed regular part and one
Riesz estimate. The deleted local zero factors are explicit. -/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler
open scoped NumberField Classical BigOperators

universe u
variable {K : Type u} [Field K] [NumberField K]
variable {D : Parameters K} {F : CuspEigen K}

/-- The endomorphism space of a rank-two parameter has dimension 1, 2 or 4.
The irreducible case includes the special block in Weil × SL₂ notation. -/
inductive PairShape
  | irreducibleBlock
  | distinct
  | repeated

def PairShape.multiplicity : PairShape → ℕ
  | .irreducibleBlock => 1
  | .distinct => 2
  | .repeated => 4

theorem PairShape.bounds (s : PairShape) :
    1 ≤ s.multiplicity ∧ s.multiplicity ≤ 4 := by
  cases s <;> decide

def linearFactor (x t : ℝ) : ℝ := if 0 < x then t - 2*x else 1

theorem linearFactor_zero {x t : ℝ} (h : linearFactor x t = 0) :
    0 < x ∧ 2*x = t := by
  unfold linearFactor at h
  split_ifs at h with hx
  · exact ⟨hx, (sub_eq_zero.mp h).symm⟩
  · norm_num at h

theorem linearFactor_continuous (x : ℝ) : Continuous (linearFactor x) := by
  by_cases h : 0 < x
  · have he : linearFactor x = fun t => t - 2*x := by funext t; simp [linearFactor, h]
    rw [he]
    exact continuous_id.sub continuous_const
  · have he : linearFactor x = fun _ => 1 := by funext t; simp [linearFactor, h]
    rw [he]
    exact continuous_const

def poleTotal (F : CuspEigen K) (s : Place K → PairShape) : ℕ :=
  (∑ v ∈ F.bad, (s (.inl v)).multiplicity) +
    ∑ v : NumberField.InfinitePlace K, (s (.inr v)).multiplicity

theorem poleTotal_pos (F : CuspEigen K) (s : Place K → PairShape) :
    0 < poleTotal F s := by
  have hi : 0 < ∑ v : NumberField.InfinitePlace K, (s (.inr v)).multiplicity :=
    Finset.sum_pos (fun v _ => (s (.inr v)).bounds.1) Finset.univ_nonempty
  unfold poleTotal
  exact hi.trans_le (Nat.le_add_left _ _)

def removedPolynomial (D : Parameters K) (F : CuspEigen K) (t : ℝ) : ℝ :=
  (∏ v ∈ F.bad, linearFactor (thetaOn D F (.inl v)) t) *
    ∏ v : NumberField.InfinitePlace K, linearFactor (thetaOn D F (.inr v)) t

theorem removedPolynomial_continuous (D : Parameters K) (F : CuspEigen K) :
    ContinuousOn (removedPolynomial D F) (Set.Icc (0 : ℝ) (1/4)) := by
  have hf := continuousOn_finsetProd (f := fun v => linearFactor (thetaOn D F (.inl v)))
      (t := Set.Icc (0 : ℝ) (1/4)) F.bad (fun _ _ => (linearFactor_continuous _).continuousOn)
  have hi := continuousOn_finsetProd (f := fun v => linearFactor (thetaOn D F (.inr v)))
      (t := Set.Icc (0 : ℝ) (1/4)) Finset.univ (fun _ _ => (linearFactor_continuous _).continuousOn)
  exact hf.mul hi

theorem exposed_root {t : ℝ} (h : removedPolynomial D F t = 0) :
    ∃ v, omitted F v ∧ 0 < thetaOn D F v ∧ 2 * thetaOn D F v = t := by
  unfold removedPolynomial at h
  rcases mul_eq_zero.mp h with hf | hi
  · obtain ⟨v, hv, hz⟩ := Finset.prod_eq_zero_iff.mp hf
    exact ⟨.inl v, hv, linearFactor_zero hz⟩
  · obtain ⟨v, _, hz⟩ := Finset.prod_eq_zero_iff.mp hi
    exact ⟨.inr v, trivial, linearFactor_zero hz⟩

theorem removed_origin (D : Parameters K) (F : CuspEigen K) :
    removedPolynomial D F 0 ≠ 0 := by
  intro h
  obtain ⟨_, _, hp, he⟩ := exposed_root h
  linarith only [hp, he]

/-- W is the product of the regularized completion and the regularized
local reciprocals. W may have either sign. All positive-exponent roots
have been separated off into removedPolynomial. -/
structure RegularPart (K : Type u) [Field K] [NumberField K] where
  shape : Place K → PairShape
  W : ℝ → ℝ
  cont : ContinuousOn W (Set.Icc (0 : ℝ) (1/4))
  nz : ∀ t ∈ Set.Icc (0 : ℝ) (1/4), W t ≠ 0

def reflected (D : Parameters K) (F : CuspEigen K) (P : RegularPart K) (t : ℝ) : ℝ :=
  t^(poleTotal F P.shape - 1) * (P.W t * removedPolynomial D F t)

def gridUnit (D : Parameters K) (F : CuspEigen K) (P : RegularPart K) (t : ℝ) : ℝ :=
  ((2 : ℝ)^(1+t) - 1) * (P.W t * removedPolynomial D F t)

theorem gridUnit_continuous (D : Parameters K) (F : CuspEigen K) (P : RegularPart K) :
    ContinuousOn (gridUnit D F P) (Set.Icc (0 : ℝ) (1/4)) := by
  have hc : Continuous (fun t : ℝ => (2 : ℝ)^(1+t) - 1) := by
    fun_prop (disch := norm_num)
  exact hc.continuousOn.mul (P.cont.mul (removedPolynomial_continuous D F))

theorem gridUnit_origin (D : Parameters K) (F : CuspEigen K) (P : RegularPart K) :
    gridUnit D F P 0 ≠ 0 := by
  unfold gridUnit
  apply mul_ne_zero
  · norm_num
  · exact mul_ne_zero (P.nz 0 (by constructor <;> norm_num)) (removed_origin D F)

theorem reflected_divisor (P : RegularPart K) {t : ℝ}
    (ht : 0 < t) (hu : t ≤ 1/4) (h : leading (reflected D F P) t = 0) :
    ∃ v, omitted F v ∧ 2 * thetaOn D F v = t := by
  have hpos : (1 : ℝ) < (2 : ℝ)^(1+t) :=
    Real.one_lt_rpow (by norm_num) (by linarith)
  have he : removedPolynomial D F t = 0 := by
    by_contra hn
    unfold leading reflected at h
    exact mul_ne_zero (sub_pos.mpr hpos).ne'
      (mul_ne_zero (pow_ne_zero _ ht.ne')
        (mul_ne_zero (P.nz t ⟨ht.le,hu⟩) hn)) h
  obtain ⟨v, hv, _, hv'⟩ := exposed_root he
  exact ⟨v, hv, hv'⟩

/-- Both the zero count at the origin and support away from it are derived. -/
def buildComparison (P : RegularPart K) (R : OneScale F (reflected D F P)) :
    Comparison D F where
  value := reflected D F P
  expansions := R.expansions
  divisor := fun _ ht hu h => reflected_divisor P ht hu h
  pole := fun v => (P.shape v).multiplicity
  degree := fun v => (P.shape v).bounds.2
  order := poleTotal F P.shape - 1
  order_eq := Nat.sub_add_cancel (poleTotal_pos F P.shape)
  unitPart := gridUnit D F P
  continuous := gridUnit_continuous D F P
  origin := gridUnit_origin D F P
  factorization := by
    intro t _
    unfold leading reflected gridUnit
    ring

end R07GL2.LitSym
end
