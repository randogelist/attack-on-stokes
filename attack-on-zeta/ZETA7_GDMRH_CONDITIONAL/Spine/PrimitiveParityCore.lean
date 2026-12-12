import ZETA7_GDMRH_CONDITIONAL.Spine.PrimitiveCharacterCore
import ZETA7_GDMRH_CONDITIONAL.Spine.PrimitiveEulerResponse
import Mathlib.Analysis.Normed.Group.Bounded

/-! BX-05: exact finite parity and principal coefficient identities.
The full-disk estimate is proved in FullDiskComparison, independently
of the older real-axis compactness proof. -/
set_option autoImplicit false
noncomputable section
open Complex Set
open scoped BigOperators Topology

namespace Zeta7GDMRH

open LanglandsAssembly.AHVRPNTSharpCutoff

def centeredGamma (ε : ℂ) (s : ℂ) : ℂ :=
  (Complex.digamma ((s + ε) / 2) -
    Complex.digamma (((2 : ℂ) + ε) / 2)) / 2

def characterCenteredGamma {c : ℕ} (χ : DirichletCharacter ℂ c)
    (s : ℂ) : ℂ := by
  classical
  exact if χ.Even then centeredGamma 0 s else centeredGamma 1 s

theorem characterCenteredGamma_parity {c : ℕ}
    (χ : DirichletCharacter ℂ c) (s : ℂ) :
    characterCenteredGamma χ s =
      (centeredGamma 0 s + centeredGamma 1 s) / 2 +
      χ (-1) * ((centeredGamma 0 s - centeredGamma 1 s) / 2) := by
  classical
  rcases χ.even_or_odd with he | ho
  · have hval : χ (-1) = 1 := he
    rw [characterCenteredGamma, if_pos he, hval]
    ring
  · have hval : χ (-1) = -1 := ho
    rw [characterCenteredGamma, if_neg ho.not_even, hval]
    ring

private theorem natCast_pred_level_eq_neg_one {m c : ℕ} [NeZero m]
    (hc : c ∣ m) : ((m - 1 : ℕ) : ZMod c) = -1 := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  rw [Nat.cast_sub hm, Nat.cast_one, (ZMod.natCast_eq_zero_iff m c).mpr hc] <;> simp

/-- Sum of the even/odd gamma responses in the actual primitive direction. -/
def weightedCenteredGamma {L q : ℕ} [NeZero q] (a : ZMod q) (s : ℂ) : ℂ :=
  ∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
    kingsGaussCoefficient a ψ *
      characterCenteredGamma (kingsJoinedCharacter η ψ).primitiveCharacter s

theorem weightedCenteredGamma_eq_twoMoments {L q : ℕ} [NeZero L] [NeZero q]
    (a : ZMod q) (s : ℂ) :
    weightedCenteredGamma (L := L) a s =
      primitiveGaussAggregate (L := L) a 1 *
        ((centeredGamma 0 s + centeredGamma 1 s) / 2) +
      primitiveGaussAggregate (L := L) a (L * q - 1) *
        ((centeredGamma 0 s - centeredGamma 1 s) / 2) := by
  classical
  letI : NeZero (L * q) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne q)⟩
  unfold weightedCenteredGamma primitiveGaussAggregate
  simp only [characterCenteredGamma_parity, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro η _
  apply Finset.sum_congr rfl
  intro ψ _
  rw [natCast_pred_level_eq_neg_one (kingsJoinedCharacter η ψ).conductor_dvd_level]
  simp only [Nat.cast_one, map_one]
  ring

/-- The only primitive conductor-one contribution is the principal pair. -/
theorem kingsJoined_conductor_one_iff {L q : ℕ} [NeZero L] [NeZero q]
    (η : DirichletCharacter ℂ L) (ψ : DirichletCharacter ℂ q)
    (hc : L.Coprime q) :
    (kingsJoinedCharacter η ψ).conductor = 1 ↔ η = 1 ∧ ψ = 1 := by
  have hη : η = 1 ↔ η.conductor = 1 :=
    DirichletCharacter.eq_one_iff_conductor_eq_one
  have hψ : ψ = 1 ↔ ψ.conductor = 1 :=
    DirichletCharacter.eq_one_iff_conductor_eq_one
  rw [kingsJoined_conductor η ψ hc]
  constructor
  · intro h
    have hηd : η.conductor ∣ 1 := ⟨ψ.conductor, h.symm⟩
    have hψd : ψ.conductor ∣ 1 :=
      ⟨η.conductor, h.symm.trans (Nat.mul_comm _ _)⟩
    exact ⟨hη.mpr (Nat.dvd_one.mp hηd), hψ.mpr (Nat.dvd_one.mp hψd)⟩
  · rintro ⟨hη1, hψ1⟩
    rw [hη.mp hη1, hψ.mp hψ1, Nat.one_mul]

theorem weightedPrincipalCoefficient {L q : ℕ} [NeZero L] [NeZero q]
    (hc : L.Coprime q) (a : ZMod q) :
    (∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
      kingsGaussCoefficient a ψ *
        (if (kingsJoinedCharacter η ψ).conductor = 1 then (1 : ℂ) else 0)) =
      kingsGaussCoefficient a 1 := by
  classical
  simp_rw [kingsJoined_conductor_one_iff _ _ hc]
  simp [mul_ite, ite_and]

end Zeta7GDMRH
