import ZETA7_GDMRH_CONDITIONAL.Spine.ResidueCancellation
import ZETA7_GDMRH_CONDITIONAL.Spine.CenteredSlice
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Algebra.Order.Floor.Ring

/-!
The actual finite Gauss direction, its exact character reconstruction,
and integer-lift normalization of the selected rational approximants.
No analytic hypothesis is required for these arithmetic identities.
-/
set_option autoImplicit false
noncomputable section
open Polynomial Finset Filter Topology
open AttackOnZetaSeriousCandidateKGRH
open scoped BigOperators ComplexConjugate Topology

namespace Zeta7GDMRH

def kingsFieldPhase {q : ℕ} [NeZero q] (a b : ZMod q) : ℂ :=
  ZMod.stdAddChar ((kingsFieldPolynomial a).eval b)

def kingsGaussCoefficient {q : ℕ} [NeZero q] (a : ZMod q)
    (ψ : DirichletCharacter ℂ q) : ℂ :=
  (∑ u ∈ (Finset.univ : Finset (ZMod q)).erase 0,
    kingsFieldPhase a u * ψ u⁻¹) / ((q : ℂ) - 1)

/-- The inverse-character convention is precisely the conjugate convention
used in the frozen Gauss coefficients. -/
theorem kingsGaussCoefficient_eq_conj {q : ℕ} [NeZero q] [Fact q.Prime]
    (a : ZMod q) (ψ : DirichletCharacter ℂ q) :
    kingsGaussCoefficient a ψ =
      (∑ u ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        kingsFieldPhase a u * conj (ψ u)) / ((q : ℂ) - 1) := by
  unfold kingsGaussCoefficient
  congr 1
  apply Finset.sum_congr rfl
  intro u _
  have h : ψ u⁻¹ = conj (ψ u) := by
    rw [← MulChar.inv_apply', ← MulChar.star_apply', RCLike.star_def]
  rw [h]

theorem kingsGaussCoefficient_one {q : ℕ} [NeZero q] [Fact q.Prime]
    (a : ZMod q) :
    kingsGaussCoefficient a (1 : DirichletCharacter ℂ q) = kingsPrincipalResidue a := by
  rw [kingsPrincipalResidue_eq_nonzeroSum]
  unfold kingsGaussCoefficient
  congr 1
  apply Finset.sum_congr rfl
  intro u hu
  have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (inv_ne_zero hu0)), mul_one]
  rfl

theorem kingsGauss_inversion {q : ℕ} [NeZero q] [Fact q.Prime]
    (a b : ZMod q) :
    (∑ ψ : DirichletCharacter ℂ q, kingsGaussCoefficient a ψ * ψ b) =
      if b = 0 then 0 else kingsFieldPhase a b := by
  classical
  let S : Finset (ZMod q) := Finset.univ.erase 0
  let c : ℂ := (q : ℂ) - 1
  have hp : q.Prime := Fact.out
  have hc : c ≠ 0 := by
    dsimp [c]
    apply sub_ne_zero.mpr
    have hq2 : 2 ≤ q := hp.two_le
    exact_mod_cast (show q ≠ 1 by omega)
  have hphi : (q.totient : ℂ) = c := by
    dsimp [c]
    rw [Nat.totient_prime hp, Nat.cast_sub hp.one_le, Nat.cast_one]
  calc
    _ = ∑ ψ : DirichletCharacter ℂ q,
        (∑ u ∈ S, kingsFieldPhase a u * (ψ u⁻¹ * ψ b)) / c := by
      apply Finset.sum_congr rfl
      intro ψ _
      change ((∑ u ∈ S, kingsFieldPhase a u * ψ u⁻¹) / c) * ψ b = _
      rw [div_mul_eq_mul_div, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ = (∑ ψ : DirichletCharacter ℂ q,
        ∑ u ∈ S, kingsFieldPhase a u * (ψ u⁻¹ * ψ b)) / c := by
      rw [← Finset.sum_div]
    _ = (∑ u ∈ S, kingsFieldPhase a u *
        (∑ ψ : DirichletCharacter ℂ q, ψ u⁻¹ * ψ b)) / c := by
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.mul_sum]
    _ = (∑ u ∈ S, kingsFieldPhase a u * (if u = b then c else 0)) / c := by
      congr 1
      apply Finset.sum_congr rfl
      intro u hu
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ
        (isUnit_iff_ne_zero.mpr hu0) b, hphi]
    _ = _ := by
      by_cases hb : b = 0
      · subst b
        have hz : (∑ u ∈ S, kingsFieldPhase a u * (if u = 0 then c else 0)) = 0 := by
          apply Finset.sum_eq_zero
          intro u hu
          have hu0 : u ≠ 0 := (Finset.mem_erase.mp hu).1
          simp [hu0]
        rw [hz, zero_div, if_pos rfl]
      · simp [mul_ite, S, hb, hc]

/-- Exact progression selector times the nonzero-residue Gauss inversion.
The q-divisible part is zero here and must be restored by the exceptional
prime correction, not discarded from the KINGS prime series. -/
theorem kingsGauss_progression_projection {L q : ℕ} [NeZero L] [NeZero q]
    [Fact q.Prime] (a b : ZMod q) (u : ZMod L) :
    (∑ η : DirichletCharacter ℂ L, ∑ ψ : DirichletCharacter ℂ q,
      η u * (kingsGaussCoefficient a ψ * ψ b)) =
      (if u = 1 then (L.totient : ℂ) else 0) *
        (if b = 0 then 0 else kingsFieldPhase a b) := by
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, DirichletCharacter.sum_characters_eq ℂ u,
    kingsGauss_inversion]

theorem kingsFieldPolynomial_eval_natCast {q : ℕ} (a : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    (kingsFieldPolynomial (a : ZMod q)).eval (n : ZMod q) =
      ((a * (kingsPolynomial 3 n : ℤ) : ℤ) : ZMod q) := by
  simp only [kingsFieldPolynomial, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_one,
    kingsPolynomial, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow]
  norm_num
  rw [Nat.cast_sub hn, Nat.cast_one]

theorem kingsFieldPhase_eq_phaseAt {q : ℕ} [NeZero q] (a : ℤ) (n : ℕ)
    (hn : 1 ≤ n) :
    kingsFieldPhase (a : ZMod q) (n : ZMod q) =
      phaseAt 3 n ((a : ℝ) / (q : ℝ)) := by
  rw [kingsFieldPhase, kingsFieldPolynomial_eval_natCast a n hn,
    ZMod.stdAddChar_coe, phaseAt]
  congr 1
  push_cast
  field_simp [NeZero.ne (q : ℂ)] <;> ring

/-- A nonzero residue has an integer lift within distance one of any
real number. In particular we need not restrict lifts to [1,q-1]. -/
theorem exists_nonzero_lift_within_one {q : ℕ} [Fact q.Prime] (x : ℝ) :
    ∃ a : ℤ, (a : ZMod q) ≠ 0 ∧ |(a : ℝ) - x| ≤ 1 := by
  let m : ℤ := ⌊x⌋
  have hm : (m : ℝ) ≤ x := Int.floor_le x
  have hm' : x < (m : ℝ) + 1 := Int.lt_floor_add_one x
  by_cases h : (m : ZMod q) = 0
  · refine ⟨m + 1, ?_, ?_⟩
    · rw [Int.cast_add, Int.cast_one, h, zero_add]
      exact one_ne_zero
    · rw [Int.cast_add, Int.cast_one, abs_of_nonneg (by linarith : 0 ≤ (m : ℝ) + 1 - x)]
      linarith
  · refine ⟨m, h, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hm)]
    linarith

/-- Exact admissible sequence in the frozen GDMRH(3,L) slice.
The nearest representative is an INTEGER lift of a nonzero residue.
Convergence of the rational phases is proved below, not assumed. -/
structure KINGSApproximantsSeven (L : ℕ) where
  q : ℕ → ℕ
  numerator : ℕ → ℤ
  prime : ∀ j, (q j).Prime
  large : ∀ j, max L 9 < q j
  cofinal : Tendsto q atTop atTop
  nonzero : ∀ j, (numerator j : ZMod (q j)) ≠ 0
  nearest : ∀ j (b : ℤ), (b : ZMod (q j)) ≠ 0 →
    |(numerator j : ℝ) - (q j : ℝ) * oddZeta 3| ≤
      |(b : ℝ) - (q j : ℝ) * oddZeta 3|

def KINGSApproximantsSeven.phase {L : ℕ} (A : KINGSApproximantsSeven L)
    (j : ℕ) : ℝ := (A.numerator j : ℝ) / (A.q j : ℝ)

def KINGSApproximantsSeven.residue {L : ℕ} (A : KINGSApproximantsSeven L) :
    ℕ → ℂ :=
  kingsPrincipalResidueSequence A.q A.prime
    (fun j => (A.numerator j : ZMod (A.q j)))

theorem KINGSApproximantsSeven.coprime_modulus {L : ℕ} (A : KINGSApproximantsSeven L)
    (hL : 2 ≤ L) (j : ℕ) : ¬ A.q j ∣ L := by
  intro h
  have hle : A.q j ≤ L := Nat.le_of_dvd (by omega) h
  have hlarge := A.large j
  omega

theorem KINGSApproximantsSeven.phase_error {L : ℕ} (A : KINGSApproximantsSeven L)
    (j : ℕ) : |A.phase j - oddZeta 3| ≤ (A.q j : ℝ)⁻¹ := by
  letI : Fact (A.q j).Prime := ⟨A.prime j⟩
  have hq : 0 < (A.q j : ℝ) := by exact_mod_cast (A.prime j).pos
  obtain ⟨b, hb, hnear⟩ :=
    exists_nonzero_lift_within_one (q := A.q j) ((A.q j : ℝ) * oddZeta 3)
  have hnum := (A.nearest j b hb).trans hnear
  have he : A.phase j - oddZeta 3 =
      ((A.numerator j : ℝ) - (A.q j : ℝ) * oddZeta 3) / (A.q j : ℝ) := by
    unfold KINGSApproximantsSeven.phase
    field_simp [hq.ne'] <;> ring
  rw [he, abs_div, abs_of_pos hq]
  simpa only [one_div] using div_le_div_of_nonneg_right hnum hq.le

theorem KINGSApproximantsSeven.phase_tendsto {L : ℕ} (A : KINGSApproximantsSeven L) :
    Tendsto A.phase atTop (𝓝 (oddZeta 3)) := by
  have hi : Tendsto (fun j => (A.q j : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop :
        Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).comp A.cofinal
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun j => norm_nonneg _)) ?_ hi
  exact Eventually.of_forall (fun j => by simpa only [Real.norm_eq_abs] using A.phase_error j)

theorem KINGSApproximantsSeven.residue_tendsto {L : ℕ} (A : KINGSApproximantsSeven L) :
    Tendsto A.residue atTop (𝓝 0) :=
  kingsPrincipalResidueSequence_tendsto_zero A.q A.prime
    (fun j => (A.numerator j : ZMod (A.q j))) A.cofinal A.nonzero

end Zeta7GDMRH
