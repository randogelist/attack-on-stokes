/-
Copyright (c) 2026.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: attack-on-stokes contributors
-/

/-!
# Primitive affine-pair data

This module records the concrete coefficient data used by the strengthened
Hardy--Littlewood B-Tier spine.  Primitivity and admissibility remain named
mathematical predicates in the receiving contract; positivity and separation
of the two forms are carried by the data itself.
-/

namespace AttackOnHardyLittlewood

/-- Two distinct positive-slope affine forms in one natural-number variable. -/
structure PrimitiveAffinePair where
  leftSlope : Nat
  leftIntercept : Nat
  rightSlope : Nat
  rightIntercept : Nat
  leftSlopePos : 0 < leftSlope
  rightSlopePos : 0 < rightSlope
  determinantSeparated :
    leftSlope * rightIntercept ≠ rightSlope * leftIntercept

namespace PrimitiveAffinePair

/-- The first affine form. -/
def leftForm (pair : PrimitiveAffinePair) (n : Nat) : Nat :=
  pair.leftSlope * n + pair.leftIntercept

/-- The second affine form. -/
def rightForm (pair : PrimitiveAffinePair) (n : Nat) : Nat :=
  pair.rightSlope * n + pair.rightIntercept

@[simp] theorem leftForm_zero (pair : PrimitiveAffinePair) :
    pair.leftForm 0 = pair.leftIntercept := by
  simp [leftForm]

@[simp] theorem rightForm_zero (pair : PrimitiveAffinePair) :
    pair.rightForm 0 = pair.rightIntercept := by
  simp [rightForm]

end PrimitiveAffinePair

end AttackOnHardyLittlewood
