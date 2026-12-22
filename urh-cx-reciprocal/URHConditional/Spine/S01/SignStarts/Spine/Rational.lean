import URHConditional.Spine.S01.SignStarts.Spine.Fifth
import URHConditional.Spine.S01.SignStarts.Spine.Tables

/-! A rational test independent of the run extremum and numerical tables. -/
set_option autoImplicit false
namespace URHConditional.S01Core.SignStarts
open TheEndOfRH
variable {m : ℕ}

def momentQ (w : Fin m → ℤ) (k : ℕ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin m, (2 : ℚ) * (w i : ℚ) * (w j : ℚ) /
    (11 - (k : ℚ) + (i.val : ℚ) + (j.val : ℚ))

theorem cast_momentQ (w : Fin m → ℤ) (k : ℕ) :
    (momentQ w k : ℝ) = moment w k := by
  unfold momentQ moment
  push_cast
  <;> rfl

def Sized (e : EulerData) : Prop :=
  (32 * e.bound ≤ e.bias ∧ e.pole ≤ e.bound) ∨ 32 * (e.bound + e.pole) ≤ e.bias

def FifthTest (w : Fin m → ℤ) : Prop := momentQ w 5 ≤ 2401 * momentQ w 0

theorem certified_of_test {e : EulerData} {N : ℕ} {w : Fin m → ℤ}
    (hb : e.Bounded) (hs : Sized e) (hw : FifthTest w) :
    Certified e N w := by
  refine certified_fifth ?_ hb hs
  rw [← moment_zero, ← cast_momentQ, ← cast_momentQ]
  unfold FifthTest at hw
  exact_mod_cast hw

theorem block_of_test {e : EulerData} {N : ℕ} {w : Fin m → ℤ}
    (hN : 2 ≤ N) (hm : m ≤ N)
    (hb : e.Bounded) (hs : Sized e) (hw : FifthTest w) :
    0 ≤ block e.toCode N (fun i => (w i : ℚ)) :=
  block_of_certified hN hm (certified_of_test hb hs hw)

theorem character_sized (D : PrimitiveDirichletFactor) : Sized (Full.character D) := by
  left
  change 32 * 1 ≤ 32 * (D.modulus + 2) ∧ (if D.modulus = 1 then 1 else 0) ≤ 1
  split <;> omega

theorem field_sized (x : LiteralDedekindValue) : Sized (Full.fieldRow x) := by
  let v := Classical.choice (Full.hasModel x)
  letI : Field v.K := v.fieldInst
  letI : NumberField v.K := v.numberInst
  left
  change 32 * (Module.finrank ℚ v.K + 1) ≤
    32 * (Module.finrank ℚ v.K + (NumberField.discr v.K).natAbs + 1) ∧
    1 ≤ Module.finrank ℚ v.K + 1
  omega

theorem local_sized (L : Full.LocalFactors)
    (h : L.poleOrder ≤ L.degreeBound + 1 ∨ L.poleOrder ≤ L.conductor + L.archBound) :
    Sized L.profile := by
  unfold Sized
  simp only [Full.LocalFactors.profile]
  omega

theorem character_test (D : PrimitiveDirichletFactor) {w : Fin m → ℤ}
    (hm : 2 ≤ m) (hw : FifthTest w) :
    0 ≤ block (Full.character D).toCode (2*m) (fun i => (w i : ℚ)) :=
  block_of_test (by omega) (by omega) (Full.character_bounded D) (character_sized D) hw

theorem field_test (x : LiteralDedekindValue) {w : Fin m → ℤ}
    (hm : 2 ≤ m) (hw : FifthTest w) :
    0 ≤ block (Full.fieldRow x).toCode (2*m) (fun i => (w i : ℚ)) :=
  block_of_test (by omega) (by omega) (Full.fieldRow_bounded x) (field_sized x) hw

/-- An explicit mixed-sign test. -/
example : FifthTest (![1, -1] : Fin 2 → ℤ) := by
  norm_num [FifthTest, momentQ, Fin.sum_univ_succ]

end URHConditional.S01Core.SignStarts
