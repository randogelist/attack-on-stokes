import OddZetaConditional.Zeta7DiscreteSeed

/-!
# Zeta(7) direct cofinal integer certificate

Reuse the checked denominator-gap predicate and the exact PhaseData
interface. A single modular remainder test is sufficient. No Vaughan,
Mellin, Jensen, circle, or RH theorem is required by the generic direct
receiver. The only provider and research condition are PhaseData 3 and
cofinal success of the finite remainder check on that SAME phase.

The source proves the residue/real-distance equivalence, the implication
from the fixed t=1 denominator-gap checker, and the direct irrationality
contradiction. The cofinal witness itself is NOT constructed.

Prepared source, not a native work pass. No new custom axiom or sorry.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7DirectCofinal

open Zeta7DiscreteSeed

/-- 2^(m+1), the reciprocal of the tested lattice separation. -/
def residueScale (m : ℕ) : ℕ := 2 * determinantOrder m

theorem residueScale_pos (m : ℕ) : 0 < residueScale m := by
  unfold residueScale determinantOrder
  positivity

/-- The two exact integer inequalities express the minimum of the
Euclidean residue and its distance from the next multiple. -/
def ResidueConditions (a : ℤ) (p m : ℕ) : Prop :=
  0 < p ∧
  (p : ℤ) ≤ (residueScale m : ℤ) * (a % (p : ℤ)) ∧
  (p : ℤ) ≤ (residueScale m : ℤ) * ((p : ℤ) - a % (p : ℤ))

instance (a : ℤ) (p m : ℕ) : Decidable (ResidueConditions a p m) := by
  unfold ResidueConditions
  infer_instance

def residueCheck (a : ℤ) (p m : ℕ) : Bool :=
  decide (ResidueConditions a p m)

theorem residueCheck_iff (a : ℤ) (p m : ℕ) :
    residueCheck a p m = true ↔ ResidueConditions a p m := by
  simp [residueCheck]

/-- Synthetic checker examples, not witnesses for the actual zeta phase. -/
theorem residueCheck_demo_pass : residueCheck 2 5 1 = true := by decide
theorem residueCheck_demo_fail : residueCheck 1 11 1 = false := by decide

noncomputable section

/-- The real-distance condition is attached to the literal same numerator
and denominator, not to an independently selected phase. -/
def LatticeSeparated (a : ℤ) (p m : ℕ) : Prop :=
  ∀ z : ℤ, 1 / (residueScale m : ℝ) ≤
    |(a : ℝ) / (p : ℝ) - (z : ℝ)|

/-- Quotient/remainder readout with positive modulus. -/
private theorem quotient_readout (a : ℤ) (p : ℕ) (hp : 0 < p) :
    (a : ℝ) / (p : ℝ) =
      ((a / (p : ℤ) : ℤ) : ℝ) +
      ((a % (p : ℤ) : ℤ) : ℝ) / (p : ℝ) := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hd : ((a % (p : ℤ) : ℤ) : ℝ) +
      (p : ℝ) * ((a / (p : ℤ) : ℤ) : ℝ) = (a : ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv a (p : ℤ))
  calc
    _ = (((a % (p : ℤ) : ℤ) : ℝ) +
        (p : ℝ) * ((a / (p : ℤ) : ℤ) : ℝ)) / (p : ℝ) := by
          rw [hd]
    _ = _ := by
      field_simp [hpR.ne'] <;> ring

/-- Exact, two-sided correctness of the executable residue test. -/
theorem RESIDUE_CHECK_IFF_LATTICE_SEPARATION
    (a : ℤ) (p m : ℕ) (hp : 0 < p) :
    residueCheck a p m = true ↔ LatticeSeparated a p m := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hpI : 0 < (p : ℤ) := by exact_mod_cast hp
  have hD : 0 < (residueScale m : ℝ) := by
    exact_mod_cast (residueScale_pos m)
  let r : ℤ := a % (p : ℤ)
  let b : ℤ := a / (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg a hpI.ne'
  have hrp : r < (p : ℤ) := Int.emod_lt_of_pos a hpI
  have hrR : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hrpR : (r : ℝ) < (p : ℝ) := by exact_mod_cast hrp
  have heq : (a : ℝ) / (p : ℝ) = (b : ℝ) + (r : ℝ) / (p : ℝ) :=
    quotient_readout a p hp
  rw [residueCheck_iff]
  constructor
  · intro H z
    have h₁ : (p : ℝ) ≤ (residueScale m : ℝ) * (r : ℝ) := by
      exact_mod_cast H.2.1
    have h₂ : (p : ℝ) ≤ (residueScale m : ℝ) * ((p : ℝ) - (r : ℝ)) := by
      exact_mod_cast H.2.2
    have hL : 1 / (residueScale m : ℝ) ≤ (r : ℝ) / (p : ℝ) := by
      apply (div_le_div_iff₀ hD hpR).2
      simpa only [one_mul, mul_comm] using h₁
    have hU : 1 / (residueScale m : ℝ) ≤
        ((p : ℝ) - (r : ℝ)) / (p : ℝ) := by
      apply (div_le_div_iff₀ hD hpR).2
      simpa only [one_mul, mul_comm] using h₂
    have hU' : 1 / (residueScale m : ℝ) ≤ 1 - (r : ℝ) / (p : ℝ) := by
      rw [sub_div, div_self hpR.ne'] at hU
      exact hU
    by_cases hz : z ≤ b
    · have hzR : (z : ℝ) ≤ (b : ℝ) := by exact_mod_cast hz
      have hh : 1 / (residueScale m : ℝ) ≤
          (a : ℝ) / (p : ℝ) - (z : ℝ) := by
        rw [heq]
        linarith only [hL, hzR]
      exact hh.trans (le_abs_self _)
    · have hz' : b + 1 ≤ z := by omega
      have hzR : (b : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz'
      have hh : 1 / (residueScale m : ℝ) ≤
          -((a : ℝ) / (p : ℝ) - (z : ℝ)) := by
        rw [heq]
        linarith only [hU', hzR]
      exact hh.trans (neg_le_abs _)
  · intro H
    have hL := H b
    have hU := H (b + 1)
    have hLid : (a : ℝ) / (p : ℝ) - (b : ℝ) = (r : ℝ) / (p : ℝ) := by
      rw [heq]
      ring
    have hUid : (a : ℝ) / (p : ℝ) - ((b + 1 : ℤ) : ℝ) =
        (r : ℝ) / (p : ℝ) - 1 := by
      rw [heq]
      push_cast
      ring
    have hfrac : (r : ℝ) / (p : ℝ) ≤ 1 :=
      (div_le_iff₀ hpR).2 (by simpa only [one_mul] using hrpR.le)
    rw [hLid, abs_of_nonneg (div_nonneg hrR hpR.le)] at hL
    rw [hUid, abs_of_nonpos (sub_nonpos.mpr hfrac), neg_sub] at hU
    have hU' : 1 / (residueScale m : ℝ) ≤
        ((p : ℝ) - (r : ℝ)) / (p : ℝ) := by
      rw [sub_div, div_self hpR.ne']
      exact hU
    have h₁ := (div_le_div_iff₀ hD hpR).mp hL
    have h₂ := (div_le_div_iff₀ hD hpR).mp hU'
    refine ⟨hp, ?_, ?_⟩
    · have hh : (p : ℝ) ≤ (residueScale m : ℝ) * (r : ℝ) := by
        simpa only [one_mul, mul_comm] using h₁
      exact_mod_cast hh
    · have hh : (p : ℝ) ≤ (residueScale m : ℝ) * ((p : ℝ) - (r : ℝ)) := by
        simpa only [one_mul, mul_comm] using h₂
      exact_mod_cast hh

/-- A finite denominator row must leave the value 1 before reaching
a prime modulus. No monotonicity of the supplied row is required. -/
private theorem firstExit (q : ℕ → ℕ) (hfirst : q 0 = 1) :
    ∀ n : ℕ, 1 < q n →
      ∃ i : ℕ, i < n ∧ q i ≤ 1 ∧ 1 < q (i + 1) := by
  intro n
  induction n with
  | zero =>
    intro h
    rw [hfirst] at h
    omega
  | succ n ih =>
    intro h
    by_cases hn : q n ≤ 1
    · exact ⟨n, Nat.lt_succ_self n, hn, h⟩
    · obtain ⟨i, hi, hq, hnq⟩ := ih (lt_of_not_ge hn)
      exact ⟨i, hi.trans (Nat.lt_succ_self n), hq, hnq⟩

theorem fixedGap_smallDenominator (a : ℤ) (p m : ℕ) (hp : 1 < p)
    (R : GapRow) (H : RowConditions a p m 1 R) :
    ∃ (b : ℤ) (q : ℕ), 2 ≤ q ∧ q ≤ determinantOrder m ∧
      ReducedApprox a p b q := by
  rcases H with ⟨_ht, _hsize, hfirst, hlast, happ, hgap⟩
  have hf : 1 < R.q R.last := by rw [hlast]; exact hp
  obtain ⟨i, hi, hlow, hhigh⟩ := firstExit R.q hfirst R.last hf
  have hA := happ i (Finset.mem_range.mpr (hi.trans (Nat.lt_succ_self _)))
  have hB := happ (i + 1) (Finset.mem_range.mpr (Nat.succ_lt_succ hi))
  have hqi : R.q i = 1 := by
    have hpos := hA.1
    omega
  have hg := hgap i (Finset.mem_range.mpr hi)
  have hupper : R.q (i + 1) ≤ determinantOrder m := by
    simpa [hqi, determinantOrder] using hg
  exact ⟨R.b (i + 1), R.q (i + 1), hhigh, hupper, hB⟩

private theorem natAbs_real (z : ℤ) :
    (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [Nat.cast_natAbs, Int.cast_abs]

/-- Reduced cross-product approximants cannot approach an integer too
closely. The finite checker already carries all hypotheses here. -/
theorem reducedApprox_integer_separation (a b z : ℤ) (p q : ℕ)
    (hp : 0 < p) (hq2 : 2 ≤ q) (H : ReducedApprox a p b q) :
    1 / (2 * (q : ℝ)) ≤ |(a : ℝ) / (p : ℝ) - (z : ℝ)| := by
  have hpR : 0 < (p : ℝ) := by exact_mod_cast hp
  have hqR : 0 < (q : ℝ) := by exact_mod_cast H.1
  have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hndvd : ¬ (q : ℤ) ∣ b := by
    intro hd
    have hg : q ∣ Nat.gcd b.natAbs q :=
      Nat.dvd_gcd (Int.natCast_dvd.mp hd) (dvd_refl q)
    rw [H.2.1] at hg
    have hh := Nat.le_of_dvd (by decide : 0 < (1 : ℕ)) hg
    omega
  have hnonzero : b - z * (q : ℤ) ≠ 0 := by
    intro hz
    apply hndvd
    refine ⟨z, ?_⟩
    simpa only [mul_comm] using sub_eq_zero.mp hz
  have huNat : 1 ≤ (b - z * (q : ℤ)).natAbs :=
    Nat.one_le_of_lt (Int.natAbs_pos.mpr hnonzero)
  have hu : (1 : ℝ) ≤ ((b - z * (q : ℤ)).natAbs : ℝ) := by
    exact_mod_cast huNat
  rw [natAbs_real] at hu
  push_cast at hu
  have huEq : (b : ℝ) - (z : ℝ) * (q : ℝ) =
      ((b : ℝ) / (q : ℝ) - (z : ℝ)) * (q : ℝ) := by
    field_simp [hqR.ne'] <;> ring
  rw [huEq, abs_mul, abs_of_nonneg hqR.le] at hu
  have hdist : 1 / (q : ℝ) ≤ |(b : ℝ) / (q : ℝ) - (z : ℝ)| :=
    (div_le_iff₀ hqR).2 (by simpa only [mul_comm] using hu)
  have hc : ((a * (q : ℤ) - b * (p : ℤ)).natAbs : ℝ) *
      (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast H.2.2
  rw [natAbs_real] at hc
  push_cast at hc
  have hcEq : (a : ℝ) * (q : ℝ) - (b : ℝ) * (p : ℝ) =
      ((a : ℝ) / (p : ℝ) - (b : ℝ) / (q : ℝ)) * ((p : ℝ) * (q : ℝ)) := by
    field_simp [hpR.ne', hqR.ne'] <;> ring
  rw [hcEq, abs_mul, abs_of_nonneg (mul_nonneg hpR.le hqR.le)] at hc
  have happrox : |(a : ℝ) / (p : ℝ) - (b : ℝ) / (q : ℝ)| ≤
      1 / (q : ℝ) ^ 2 := by
    apply (le_div_iff₀ (pow_pos hqR 2)).2
    by_contra hn
    have hbad := mul_lt_mul_of_pos_left (lt_of_not_ge hn) hpR
    nlinarith only [hc, hbad]
  have htri := abs_sub_le ((b : ℝ) / (q : ℝ)) ((a : ℝ) / (p : ℝ)) (z : ℝ)
  rw [abs_sub_comm ((b : ℝ) / (q : ℝ)) ((a : ℝ) / (p : ℝ))] at htri
  have hhalf : 1 / (q : ℝ)^2 ≤ 1 / (2 * (q : ℝ)) := by
    apply (div_le_div_iff₀ (pow_pos hqR 2) (mul_pos (by norm_num) hqR)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hq2R) hqR.le]
  have htwice : (1 : ℝ) / (q : ℝ) = 2 * (1 / (2 * (q : ℝ))) := by
    field_simp [hqR.ne'] <;> ring
  linarith only [hdist, happrox, htri, hhalf, htwice]

theorem fixedGap_to_residueCheck (a : ℤ) (p m : ℕ) (hp : 1 < p)
    (R : GapRow) (H : finiteGapCheck a p m 1 R = true) :
    residueCheck a p m = true := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨b, q, hq2, hqn, hA⟩ :=
    fixedGap_smallDenominator a p m hp R ((finiteGapCheck_iff a p m 1 R).mp H)
  apply (RESIDUE_CHECK_IFF_LATTICE_SEPARATION a p m hp0).2
  intro z
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hA.1
  have hD : 0 < (residueScale m : ℝ) := by exact_mod_cast (residueScale_pos m)
  have hqnR : (q : ℝ) ≤ (determinantOrder m : ℝ) := by exact_mod_cast hqn
  have hh : 1 / (residueScale m : ℝ) ≤ 1 / (2 * (q : ℝ)) := by
    apply (div_le_div_iff₀ hD (mul_pos (by norm_num) hqR)).2
    simp only [one_mul, residueScale, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hqnR]
  exact hh.trans (reducedApprox_integer_separation a b z p q hp0 hq2 hA)

/-- This is the entire remaining finite-check cofinality input. -/
def CofinalResidueCheck (P : PhaseData 3) : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    residueCheck (P.numerator m) (P.modulus m) m = true

def CofinalFixedGapTest (P : PhaseData 3) : Prop :=
  ∀ N : ℕ, ∃ (m : ℕ) (R : GapRow), N ≤ m ∧
    finiteGapCheck (P.numerator m) (P.modulus m) m 1 R = true

theorem cofinalResidue_of_fixedGap (P : PhaseData 3)
    (G : CofinalFixedGapTest P) : CofinalResidueCheck P := by
  intro N
  obtain ⟨m, R, hm, hR⟩ := G N
  exact ⟨m, hm, fixedGap_to_residueCheck (P.numerator m) (P.modulus m) m
    (P.prime m).one_lt R hR⟩

/-- For m>=1 the rationality upper estimate at epsilon=1/2 is
strictly below the residue-check lower threshold. Prove this directly
using the actual controlled conductor and real logarithms. -/
theorem rational_error_lt_residueThreshold (P : PhaseData 3) (m : ℕ)
    (hm : 1 ≤ m) :
    Real.rpow (P.modulus m : ℝ) (-1 + (1 / 2 : ℝ)) <
      1 / (residueScale m : ℝ) := by
  have hmpos : 0 < m := zero_lt_one.trans_le hm
  have hn2 : 2 ≤ determinantOrder m := by
    unfold determinantOrder
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hm)
  have hn2R : (2 : ℝ) ≤ (determinantOrder m : ℝ) := by exact_mod_cast hn2
  have hnpos : 0 < (determinantOrder m : ℝ) := by linarith
  have hpR : 0 < (P.modulus m : ℝ) := by exact_mod_cast (P.prime m).pos
  have hD : 0 < (residueScale m : ℝ) := by exact_mod_cast (residueScale_pos m)
  have hpn : (determinantOrder m : ℝ) ^ (12 : ℕ) < (P.modulus m : ℝ) := by
    have h := P.conductorLower m hmpos
    norm_num at h
    exact_mod_cast h
  have hplog := Real.log_lt_log (pow_pos hnpos 12) hpn
  rw [Real.log_pow] at hplog
  norm_num at hplog
  have hnlog := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hn2R
  have hlog2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hDlog : Real.log (residueScale m : ℝ) =
      Real.log 2 + Real.log (determinantOrder m : ℝ) := by
    simp only [residueScale, Nat.cast_mul, Nat.cast_ofNat]
    exact Real.log_mul (by norm_num) hnpos.ne'
  have hr : Real.rpow (P.modulus m : ℝ) (-1 + (1 / 2 : ℝ)) =
      Real.exp (Real.log (P.modulus m : ℝ) * (-1 + (1 / 2 : ℝ))) :=
    Real.rpow_def_of_pos hpR (-1 + (1 / 2 : ℝ))
  rw [hr]
  calc
    _ < Real.exp (-Real.log (residueScale m : ℝ)) := by
      apply Real.exp_lt_exp.mpr
      rw [hDlog]
      linarith only [hplog, hnlog, hlog2]
    _ = 1 / (residueScale m : ℝ) := by
      rw [Real.exp_neg, Real.exp_log hD, one_div]

/-- The direct conditional capstone uses only the actual determinant phase
and cofinal integer separation; no Vaughan or spectral provider. -/
theorem ZETA7_IRRATIONAL_OF_COFINAL_RESIDUE
    (P : PhaseData 3) (G : CofinalResidueCheck P) :
    Irrational (oddZeta 3) := by
  classical
  by_contra hn
  obtain ⟨M, hM⟩ := (nearPrincipal_of_not_irrational P hn)
    (1 / 2 : ℝ) (by norm_num)
  obtain ⟨m, hm, hcheck⟩ := G (max M 1)
  have hmM : M ≤ m := (le_max_left M 1).trans hm
  have hm1 : 1 ≤ m := (le_max_right M 1).trans hm
  obtain ⟨z, hz⟩ := hM m hmM
  have hsep := (RESIDUE_CHECK_IFF_LATTICE_SEPARATION
    (P.numerator m) (P.modulus m) m (P.prime m).pos).1 hcheck z
  change 1 / (residueScale m : ℝ) ≤
    |phase P.numerator P.modulus m - (z : ℝ)| at hsep
  exact (not_lt_of_ge (hsep.trans hz))
    (rational_error_lt_residueThreshold P m hm1)

theorem ZETA7_FIXED_SEED_COFINAL_CLOSURE
    (P : PhaseData 3) (G : CofinalFixedGapTest P) :
    Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_COFINAL_RESIDUE P (cofinalResidue_of_fixedGap P G)

theorem ZETA7_FROM_ORIGINAL_COFINAL_GAP_TEST
    (P : PhaseData 3) (G : CofinalGapTest P) :
    Irrational (oddZeta 3) :=
  ZETA7_FIXED_SEED_COFINAL_CLOSURE P (G 1 (by decide))

/-- Existing O1 is the only soft provider used by this selected receiver.
The cofinal arithmetic certificate remains a theorem argument. -/
theorem ZETA7_SELECTED_RESIDUE_CLOSURE
    (G : CofinalResidueCheck Zeta7SeededClosure.selectedPhase) :
    Irrational (oddZeta 3) :=
  ZETA7_IRRATIONAL_OF_COFINAL_RESIDUE Zeta7SeededClosure.selectedPhase G

end
end AttackOnZeta.Zeta7DirectCofinal
