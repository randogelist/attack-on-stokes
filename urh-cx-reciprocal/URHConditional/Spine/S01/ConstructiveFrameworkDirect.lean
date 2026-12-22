import URHConditional.Spine.S01.SignStarts.main
import URHFive.main

/-!
The S01 checker takes the original code and a grid size.
It rejects size zero and uses the existing rational Schur recursion.
The last equivalence quantifies over original objects. It does not construct
arithmetic inputs or prove that the tests succeed.
-/

set_option autoImplicit false

namespace URHConditional.S01Core.Full.DirectGrid
open TheEndOfRH

def rawGrid (c : Code) (m : ℕ) : Pivot.MatQ m :=
  fun i j => grid c m i.val j.val

def checkGrid (c : Code) (m : ℕ) : Bool :=
  decide (0 < m) && URHFive.positiveQ m (rawGrid c m)

theorem rawGrid_symm (c : Code) (m : ℕ) :
    Pivot.SymmQ (rawGrid c m) := by
  intro i j
  change grid c m i.val j.val = grid c m j.val i.val
  unfold grid
  rw [add_comm (sample c m i.val) (sample c m j.val),
    add_right_comm (11 : ℚ) (i.val : ℚ) (j.val : ℚ)]
  by_cases h : i.val = j.val
  · rw [h]
  · simp only [if_neg h, if_neg (Ne.symm h)]

theorem strict_iff_checkGrid (c : Code) (m : ℕ) :
    Strict c m ↔ checkGrid c m = true := by
  change (0 < m ∧ Pivot.Positive (rawGrid c m)) ↔
    (decide (0 < m) && URHFive.positiveQ m (rawGrid c m)) = true
  rw [Bool.and_eq_true, decide_eq_true_eq,
    URHFive.positiveQ_iff m _ (rawGrid_symm c m)]

theorem checkGrid_iff_pass (c : Code) (m : ℕ) :
    checkGrid c m = true ↔ Pass c m :=
  (strict_iff_checkGrid c m).symm.trans (pass_iff_strict c m).symm

theorem checkGrid_iff_certificate (c : Code) (m : ℕ) :
    checkGrid c m = true ↔
      ∃ U : URHFive.SQMat m, URHFive.checkCertificate c m U = true :=
  (checkGrid_iff_pass c m).trans (URHFive.pass_iff_checkCertificate c m)

variable {F : RHFamilyData}

/-- The bound may depend on the object. Every eligible size is tested. -/
theorem hard_iff_every_grid (A : ArithmeticInputs F) :
    HardRemainder A.data ↔
      ∀ x : (family F).Object, ∀ m : ℕ,
        2 ≤ m → (profile A.data x).bound ≤ m →
          checkGrid (profile A.data x).toCode m = true := by
  have h : HardRemainder A.data ↔ (catalogue A.data).AllGrids :=
    (partA_arithmetic_reduction A).symm.trans (stage01_iff A.data A.sizes)
  refine h.trans ?_
  constructor
  · intro all x m hm hd
    exact (strict_iff_checkGrid (profile A.data x).toCode m).mp (all x m hm hd)
  · intro checks x m hm hd
    exact (strict_iff_checkGrid (profile A.data x).toCode m).mpr (checks x m hm hd)

#print axioms rawGrid_symm
#print axioms strict_iff_checkGrid
#print axioms checkGrid_iff_pass
#print axioms checkGrid_iff_certificate
#print axioms hard_iff_every_grid

end URHConditional.S01Core.Full.DirectGrid
