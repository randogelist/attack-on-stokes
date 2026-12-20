import Mathlib
import New.Endgame.OneSidedCriterion
import New.Data.DataExist

/- Adapted from the project's RHNative.FromCompactArithmetic, RHNative.ZeroExclusion
   and the right-half-plane argument in New.Main. Uses the same arithmetic proof.
   The new analytic step accepts a bound only at modulus 18480. -/
namespace RHInterchange
open DirichletCharacter Filter Complex

def FixedPrimeBound : Prop :=
  ∀ d : Nat.Primes, (d.1 : ZMod 18480) = 9239 →
    ∀ ε : ℝ, 0 < ε / 6 ∧ ε < 1 / 100 →
      ∀ᶠ x in atTop, primeError d.1 18480 x ≤ x ^ (8 * ε + 2⁻¹ - 1)

/-- For the auxiliary prime class, 18480 divides twice (d+1) and does not
divide d+1. These are the congruences required by the compact parameters. -/
theorem auxPrimeCongruences (d : Nat.Primes) (hd : (d.1 : ZMod 18480) = 9239) :
    18480 ∣ 2 * (d.1 + 1) ∧ ¬ 18480 ∣ d.1 + 1 := by
  constructor
  · apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_two, Nat.cast_one, hd] using
      (show (2 * (9239 + 1) : ZMod 18480) = 0 by
        change (2 * (9239 + 1) : Fin 18480) = 0
        exact Fin.ext rfl)
  · intro h
    have hz := (ZMod.natCast_eq_zero_iff (d.1 + 1) 18480).mpr h
    have hn : (9239 + 1 : ZMod 18480) ≠ 0 := by
      change (9239 + 1 : Fin 18480) ≠ 0
      intro he
      exact Nat.succ_ne_zero 9239 (congrArg Fin.val he)
    exact hn (by simpa only [Nat.cast_add, Nat.cast_one, hd] using hz)

theorem fromFixedBound (H : FixedPrimeBound) : _root_.RiemannHypothesis := by
  have halfPlane (s : ℂ) (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) : riemannZeta s ≠ 0 := by
    intro hz
    have hinduced : entireL (1 : DirichletCharacter ℂ 18480) s = 0 := by
      have hprincipal : entireL (1 : DirichletCharacter ℂ 18480) = LFunctionTrivChar₁ 18480 := by
        simp [entireL]
      rw [hprincipal, LFunctionTrivChar₁, Function.update_of_ne hs1]
      simp only [LFunctionTrivChar_eq_mul_riemannZeta (N := 18480) hs1, hz, mul_zero]

    let ε : ℝ := (min s.re 1 - 1 / 2) / 64
    have hpos : (1 / 2 : ℝ) < min s.re 1 := lt_min hs (by norm_num)
    have hl := min_le_left s.re (1 : ℝ)
    have hr := min_le_right s.re (1 : ℝ)
    have hε : 0 < ε / 6 ∧ ε < 1 / 100 := by
      dsimp [ε]
      constructor <;> linarith
    have hβ : 1 / 2 < 8 * ε + (2 : ℝ)⁻¹ := by dsimp [ε]; linarith
    have hgap : 8 * ε + (2 : ℝ)⁻¹ < s.re := by dsimp [ε]; linarith
    have hu : IsUnit (9239 : ZMod 18480) :=
      .of_mul_eq_one (9239 : ZMod 18480) (by
        change (9239 * 9239 : Fin 18480) = 1
        exact Fin.ext rfl)

    refine entireL_ne_zero_of_primeError_le hβ hu (fun d hd ↦ ?_) s hgap
      (1 : DirichletCharacter ℂ 18480) hinduced
    let P : Parameters := ⟨18480, d.1, dvd_refl _, d.2, auxPrimeCongruences d hd⟩
    exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩, H d hd ε hε⟩
  intro s hz htriv hsOne
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hGamma : Gammaℝ s ≠ 0 := by
    intro hg
    obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
    cases n with
    | zero => exact hs0 (by simpa using hn)
    | succ n =>
        apply htriv
        refine ⟨n, ?_⟩
        simpa only [Nat.cast_succ, neg_mul] using hn
  have hcomp : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    simpa only [zero_mul] using (div_eq_iff hGamma).mp hz
  have hreflect : riemannZeta (1 - s) = 0 := by
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hsOne.symm),
      completedRiemannZeta_one_sub, hcomp, zero_div]
  apply le_antisymm
  · exact le_of_not_gt fun hright => halfPlane s hright hsOne hz
  · apply le_of_not_gt
    intro hleft
    exact halfPlane (1 - s) (by
      rw [Complex.sub_re, Complex.one_re]
      linarith) (by intro eq; apply hs0; exact sub_eq_self.mp eq) hreflect

#print axioms fromFixedBound
end RHInterchange
