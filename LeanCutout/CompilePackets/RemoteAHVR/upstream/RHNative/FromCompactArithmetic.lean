import RHNative.CompactPrimeError
import RHNative.ZeroExclusion

/-! Conductor-one zero exclusion using the compact arithmetic estimate at
modulus 18480 and the principal-character Euler product. -/

namespace RHNative

open DirichletCharacter Filter

/-- For the auxiliary prime class, 18480 divides twice (d+1) and does not
divide d+1. These are the congruences required by the compact parameters. -/
private theorem auxPrimeCongruences (d : Nat.Primes) (hd : (d.1 : ZMod 18480) = 9239) :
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

/-- Arithmetic for auxiliary primes in the single residue class 9239 mod
18480 excludes zeta zeros in the right-hand open critical strip. -/
theorem zeroFreeRightStrip_fromCompactArithmetic : ZetaZeroFreeRightStrip := by
  intro s hs hslt hz
  have hs1 : s ≠ 1 := fun h => (ne_of_lt hslt) (by simp [h])
  have hinduced : entireL (1 : DirichletCharacter ℂ 18480) s = 0 := by
    have hprincipal : entireL (1 : DirichletCharacter ℂ 18480) = LFunctionTrivChar₁ 18480 := by
      simp [entireL]
    rw [hprincipal, LFunctionTrivChar₁, Function.update_of_ne hs1]
    simp only [LFunctionTrivChar_eq_mul_riemannZeta (N := 18480) hs1, hz, mul_zero]

  let ε : ℝ := (s.re - 1 / 2) / 64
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
  exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩,
    CompactPrimeError.eventually_primeError_le_rpow P hε⟩

/-- Ordinary RH via the conductor-one compact arithmetic and the native
zeta functional-equation bridge. -/
theorem riemannHypothesis_fromCompactArithmetic : _root_.RiemannHypothesis :=
  riemannHypothesis_of_zeroFreeRightStrip zeroFreeRightStrip_fromCompactArithmetic

end RHNative
