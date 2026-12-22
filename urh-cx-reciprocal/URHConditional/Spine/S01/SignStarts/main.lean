import URHConditional.Spine.S01.SignStarts.Spine.Residual
import URHConditional.Spine.S01.SignStarts.Spine.Support
import URHConditional.Spine.S01.SignStarts.Spine.Prefix

/-! S01 on the full registry. The first reduction only assumes the row
bounds. The run-count corollaries have separate explicit inputs. -/
set_option autoImplicit false
namespace URHConditional.S01Core.Full

open TheEndOfRH SignStarts
variable {F : RHFamilyData}

/-- Every potentially bad vector must meet these simultaneous tests.
No side condition is silently imposed on an abstract provider. -/
def Hard (e : EulerData) {m : ℕ} (w : Fin m → ℤ) : Prop :=
  (Sized e → 2401 * momentQ w 0 < momentQ w 5 ∧ 6 < (active w).card) ∧
  (32 * (e.bound + e.pole) ≤ e.bias → 7 < (active w).card)

def HardRemainder (P : Providers F) : Prop :=
  ∀ x : (family F).Object, ∀ m : ℕ, 2 ≤ m →
    (profile P x).bound ≤ m → ∀ w : Fin m → ℤ, (∃ i j, w i * w j < 0) →
      Hard (profile P x) w →
      0 ≤ block (profile P x).toCode (2*m) (fun i => (w i : ℚ))

theorem hard_of_failure {m : ℕ} {e : EulerData} {w : Fin m → ℤ}
    (he : e.Bounded) (hm : 2 ≤ m)
    (hf : block e.toCode (2*m) (fun i => (w i : ℚ)) < 0) : Hard e w := by
  have hn := not_le.mpr hf
  have h2 : 2 ≤ 2*m := by omega
  have h3 : m ≤ 2*m := by omega
  constructor
  · intro hs
    exact ⟨lt_of_not_ge (fun h => hn (block_of_test (w := w) h2 h3 he hs h)),
      lt_of_not_ge (fun h => hn (block_of_six (w := w) h2 h3 he hs h))⟩
  · intro hp
    exact lt_of_not_ge (fun h => hn (block_of_seven (w := w) h2 h3 he hp h))

theorem partATarget_iff_hard (P : Providers F)
    (size : ∀ x, (profile P x).Bounded) :
    PartATarget P ↔ HardRemainder P := by
  refine (mixed_sign_iff P size).trans ?_
  constructor
  · exact fun h x m hm hd w hw _ => h x m hm hd w hw
  · intro h x m hm hd w hw
    by_contra! hf
    exact (not_le.mpr hf) (h x m hm hd w hw (hard_of_failure (size x) hm hf))

theorem partA_arithmetic_reduction (A : ArithmeticInputs F) :
    PartATarget A.data ↔ HardRemainder A.data :=
  partATarget_iff_hard A.data A.sizes

/-- All alternating unit vectors in any positive dimension. -/
theorem character_alternating (D : PrimitiveDirichletFactor) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ block (character D).toCode (2*m) (fun i => (alternating m i : ℚ)) :=
  block_alternating (by omega) (by omega) hm (character_bounded D) (character_sized D)

theorem field_alternating (x : LiteralDedekindValue) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ block (fieldRow x).toCode (2*m) (fun i => (alternating m i : ℚ)) :=
  block_alternating (by omega) (by omega) hm (fieldRow_bounded x) (field_sized x)

end URHConditional.S01Core.Full

namespace URHConditional.S01Core.SignStarts
open TheEndOfRH
variable {m : ℕ}

theorem zeta_runs (hr : RunExtremizer) (ht : zeta57 (2*m))
    (hm : 2 ≤ m) (w : Fin m → ℤ) (hs : (starts w).card ≤ 57) :
    0 ≤ block (Full.character Full.principal).toCode (2*m) (fun i => (w i : ℚ)) :=
  block_of_certified (by omega) (by omega)
    (certified_of_runs (law_of_run_extremizer hr m w) hs
      (uniform_zeta ht Full.principal rfl))

theorem primitive_runs (D : PrimitiveDirichletFactor) (hq : 3 ≤ D.modulus)
    (hr : RunExtremizer) (ht : primitive195 (2*m))
    (hm : 2 ≤ m) (w : Fin m → ℤ) (hs : (starts w).card ≤ 195) :
    0 ≤ block (Full.character D).toCode (2*m) (fun i => (w i : ℚ)) :=
  block_of_certified (by omega) (by omega)
    (certified_of_runs (law_of_run_extremizer hr m w) hs (uniform_primitive ht D hq))

theorem field_runs (x : LiteralDedekindValue) (hx : FieldInputs x)
    (hr : RunExtremizer) (ht : field51 (2*m))
    (hm : 2 ≤ m) (w : Fin m → ℤ) (hs : (starts w).card ≤ 51) :
    0 ≤ block (Full.fieldRow x).toCode (2*m) (fun i => (w i : ℚ)) :=
  block_of_certified (by omega) (by omega)
    (certified_of_runs (law_of_run_extremizer hr m w) hs (uniform_field ht x hx))

theorem spaced_runs (e : EulerData) (hb : e.Bounded) (hs : Sized e)
    (hr : RunExtremizer) (hm : 2 ≤ m) (w : Fin m → ℤ) (hw : Spaced (starts w)) :
    0 ≤ block e.toCode (2*m) (fun i => (w i : ℚ)) :=
  block_of_certified (by omega) (by omega)
    (certified_of_spaced (law_of_run_extremizer hr m w) hw hb hs)


theorem six_runs (hr : RunExtremizer) (e : EulerData) (hb : e.Bounded)
    (hs : Sized e) (hm : 2 ≤ m) (w : Fin m → ℤ) (hw : (starts w).card ≤ 6) :
    0 ≤ block e.toCode (2*m) (fun i => (w i : ℚ)) := by
  have he := law_of_run_extremizer hr m w
  refine block_of_certified (by omega) (by omega) ?_
  rcases hs with ⟨hl, hp⟩ | hl
  · exact certified_of_runs he hw (uniform_six e hb hl hp)
  · exact certified_of_runs he (hw.trans (by decide : 6 ≤ 7)) (uniform_seven e hb hl)

theorem seven_runs (hr : RunExtremizer) (e : EulerData) (hb : e.Bounded)
    (hs : 32 * (e.bound + e.pole) ≤ e.bias)
    (hm : 2 ≤ m) (w : Fin m → ℤ) (hw : (starts w).card ≤ 7) :
    0 ≤ block e.toCode (2*m) (fun i => (w i : ℚ)) :=
  block_of_certified (by omega) (by omega)
    (certified_of_runs (law_of_run_extremizer hr m w) hw (uniform_seven e hb hs))

end URHConditional.S01Core.SignStarts

#print axioms URHConditional.S01Core.Full.partATarget_iff_fifth
#print axioms URHConditional.S01Core.Full.partA_arithmetic_reduction
#print axioms URHConditional.S01Core.Full.character_alternating
#print axioms URHConditional.S01Core.Full.field_alternating
#print axioms URHConditional.S01Core.SignStarts.zeta_runs
#print axioms URHConditional.S01Core.SignStarts.primitive_runs
#print axioms URHConditional.S01Core.SignStarts.field_runs
