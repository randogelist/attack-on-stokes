import OddZetaConditional.Zeta7SeededClosure
import Mathlib.Tactic
import Mathlib.Data.Nat.GCD.Basic

/-!
# Zeta(7) finite denominator-gap checker and cofinal seed receiver

The finite checker reads integer pairs from an array and uses only exact
integer/natural arithmetic. It accepts a chain of reduced rational
approximants with the stated cross-product and denominator-gap bounds.
Consecutive continued-fraction convergents are one possible way to
produce such a chain; canonicity or a CF generator is not assumed.

The new theorem proves the transfer from a cofinal family of successful
finite checks and the explicit classical Vaughan estimate to the exact
SeedAdmission of Zeta7SeededClosure. No new custom axiom or sorry.

The cofinal family, a uniform Vaughan theorem import, and an executable
realization of the selected axiomatic phase are not supplied here.
Synthetic finite checker examples are not zeta(7) witnesses.
PREPARED_SOURCE: native checking is still required.
-/

set_option autoImplicit false

namespace AttackOnZeta.Zeta7DiscreteSeed

open Zeta7SmallCircle Zeta7SeededClosure

/-- Finite data: an inclusive last index and an array of numerator/denominator
pairs. The checker verifies size, endpoints, and each required entry. -/
structure GapRow where
  last : ℕ
  entries : Array (ℤ × ℕ)

def GapRow.b (R : GapRow) (i : ℕ) : ℤ :=
  (R.entries[i]?.getD (0, 0)).1

def GapRow.q (R : GapRow) (i : ℕ) : ℕ :=
  (R.entries[i]?.getD (0, 0)).2

/-- Exact reduced approximation check. For p,q>0 the last inequality
is equivalent to |a/p-b/q| <= 1/q^2. No real approximation is evaluated. -/
def ReducedApprox (a : ℤ) (p : ℕ) (b : ℤ) (q : ℕ) : Prop :=
  0 < q ∧ Nat.gcd b.natAbs q = 1 ∧
    (a * (q : ℤ) - b * (p : ℤ)).natAbs * q ≤ p

instance (a : ℤ) (p : ℕ) (b : ℤ) (q : ℕ) :
    Decidable (ReducedApprox a p b q) := by
  unfold ReducedApprox
  infer_instance

/-- Every checked denominator has an actual reduced approximation; every
successive gap satisfies q_(i+1)^t <= 2^m q_i^(100t).
No monotonicity assumption is needed for the cutoff coverage argument. -/
def RowConditions (a : ℤ) (p m t : ℕ) (R : GapRow) : Prop :=
  0 < t ∧ R.entries.size = R.last + 1 ∧ R.q 0 = 1 ∧ R.q R.last = p ∧
    (∀ i ∈ Finset.range (R.last + 1), ReducedApprox a p (R.b i) (R.q i)) ∧
    (∀ i ∈ Finset.range R.last,
      R.q (i + 1) ^ t ≤ (2 : ℕ) ^ m * R.q i ^ (100 * t))

instance (a : ℤ) (p m t : ℕ) (R : GapRow) :
    Decidable (RowConditions a p m t R) := by
  unfold RowConditions
  infer_instance

/-- Executable exact finite test. -/
def finiteGapCheck (a : ℤ) (p m t : ℕ) (R : GapRow) : Bool :=
  decide (RowConditions a p m t R)

theorem finiteGapCheck_iff (a : ℤ) (p m t : ℕ) (R : GapRow) :
    finiteGapCheck a p m t R = true ↔ RowConditions a p m t R := by
  simp [finiteGapCheck]

/-- Synthetic smoke tests; these do not use or certify the zeta phase. -/
def demoRow : GapRow := ⟨1, #[(0, 1), (1, 5)]⟩

theorem finiteGapCheck_demo_pass :
    finiteGapCheck 1 5 4 1 demoRow = true := by decide

theorem finiteGapCheck_demo_fail :
    finiteGapCheck 1 5 1 1 demoRow = false := by decide

/-- A finite chain starting at denominator 1 crosses every integer cutoff
strictly below the final denominator squared. -/
private theorem crosses (q : ℕ → ℕ) (X : ℕ) (hX : 1 ≤ X)
    (hfirst : q 0 = 1) :
    ∀ n : ℕ, X < q n ^ 2 →
      ∃ i : ℕ, i < n ∧ q i ^ 2 ≤ X ∧ X < q (i + 1) ^ 2 := by
  intro n
  induction n with
  | zero =>
    intro h
    rw [hfirst] at h
    norm_num at h
    omega
  | succ n ih =>
    intro h
    by_cases hsmall : q n ^ 2 ≤ X
    · exact ⟨n, Nat.lt_succ_self n, hsmall, h⟩
    · obtain ⟨i, hi, hlow, hhigh⟩ := ih (lt_of_not_ge hsmall)
      exact ⟨i, hi.trans (Nat.lt_succ_self n), hlow, hhigh⟩

noncomputable section

/-- The gap check implies precisely the two logarithmic inequalities
needed to estimate all three classical Vaughan terms. The final
denominator is used separately at X=p^2. -/
theorem rowReadout (a : ℤ) (p m t : ℕ) (R : GapRow)
    (H : RowConditions a p m t R) (e : ℝ) (he : 0 ≤ e)
    (hrate : Real.log 2 ≤ 200 * e * (t : ℝ))
    (X : ℕ) (hX : 2 ≤ X) (hXp : X ≤ p ^ 2) :
    ∃ (b : ℤ) (q : ℕ), ReducedApprox a p b q ∧
      2 * Real.log (q : ℝ) ≤ Real.log (X : ℝ) ∧
      Real.log (X : ℝ) / 400 ≤ e * (m : ℝ) + Real.log (q : ℝ) / 2 := by
  rcases H with ⟨ht, _hsize, hfirst, hlast, happ, hgap⟩
  have htR : 0 < (t : ℝ) := by exact_mod_cast ht
  have hX1 : 1 ≤ X := (by decide : 1 ≤ (2 : ℕ)).trans hX
  have hXpos : 0 < (X : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hX))
  have hEM : 0 ≤ e * (m : ℝ) := mul_nonneg he (Nat.cast_nonneg m)
  have hfinal : X ≤ R.q R.last ^ 2 := by
    rw [hlast]
    exact hXp
  by_cases hend : R.q R.last ^ 2 ≤ X
  · have hA := happ R.last (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have hq : 0 < (R.q R.last : ℝ) := by exact_mod_cast hA.1
    have hq1 : (1 : ℝ) ≤ (R.q R.last : ℝ) := by
      exact_mod_cast (Nat.one_le_of_lt hA.1)
    have hlowR : (R.q R.last : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hend
    have hhighR : (X : ℝ) ≤ (R.q R.last : ℝ) ^ 2 := by exact_mod_cast hfinal
    have hlow := Real.log_le_log (pow_pos hq 2) hlowR
    have hhigh := Real.log_le_log hXpos hhighR
    rw [Real.log_pow] at hlow hhigh
    norm_num at hlow hhigh
    refine ⟨R.b R.last, R.q R.last, hA, hlow, ?_⟩
    linarith only [hhigh, Real.log_nonneg hq1, hEM]
  · obtain ⟨i, hi, hlow, hhigh⟩ :=
      crosses R.q X hX1 hfirst R.last (lt_of_not_ge hend)
    have hA := happ i (Finset.mem_range.mpr (hi.trans (Nat.lt_succ_self _)))
    have hNext := happ (i + 1)
      (Finset.mem_range.mpr (Nat.succ_lt_succ hi))
    have hq : 0 < (R.q i : ℝ) := by exact_mod_cast hA.1
    have hqn : 0 < (R.q (i + 1) : ℝ) := by exact_mod_cast hNext.1
    have hlowR : (R.q i : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hlow
    have hhighR : (X : ℝ) ≤ (R.q (i + 1) : ℝ) ^ 2 := by exact_mod_cast hhigh.le
    have hloglo := Real.log_le_log (pow_pos hq 2) hlowR
    have hloghi := Real.log_le_log hXpos hhighR
    rw [Real.log_pow] at hloglo hloghi
    norm_num at hloglo hloghi
    have hgNat := hgap i (Finset.mem_range.mpr hi)
    have hgReal : (R.q (i + 1) : ℝ) ^ t ≤
        (2 : ℝ) ^ m * (R.q i : ℝ) ^ (100 * t) := by exact_mod_cast hgNat
    have hlg := Real.log_le_log (pow_pos hqn t) hgReal
    rw [Real.log_mul (ne_of_gt (pow_pos (by norm_num : (0 : ℝ) < 2) m))
      (ne_of_gt (pow_pos hq (100 * t)))] at hlg
    simp only [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlg
    have htimes := mul_le_mul_of_nonneg_left hloghi htR.le
    have hbudget := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg m)
    refine ⟨R.b i, R.q i, hA, hloglo, ?_⟩
    by_contra hn
    have hbad := mul_lt_mul_of_pos_left (lt_of_not_ge hn) htR
    nlinarith only [htimes, hlg, hbudget, hbad]

/-- Explicit uniform classical Vaughan bound in equivalent log/exp form.
For X,q>0 the terms are X/sqrt(q), X^(4/5), sqrt(X*q).
The constant is uniform in the actual phase, cutoff, and reduced
approximation. This is a theorem-import obligation, NOT a new axiom. -/
def VaughanInput (P : PhaseData 3) : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (m X : ℕ) (b : ℤ) (q : ℕ), 2 ≤ X →
      ReducedApprox (P.numerator m) (P.modulus m) b q →
      ‖primeSum P m X‖ ≤ K *
        (Real.exp (Real.log (X : ℝ) - Real.log (q : ℝ) / 2) +
         Real.exp ((4 / 5 : ℝ) * Real.log (X : ℝ)) +
         Real.exp ((Real.log (X : ℝ) + Real.log (q : ℝ)) / 2)) *
        (Real.log (2 * (X : ℝ))) ^ (4 : ℕ)

/-- Every cutoff on a successful row satisfies the desired saving, with
an explicit uniform majorant. -/
theorem row_to_minorArc (P : PhaseData 3) (K : ℝ) (hK : 0 < K)
    (V : ∀ (m X : ℕ) (b : ℤ) (q : ℕ), 2 ≤ X →
      ReducedApprox (P.numerator m) (P.modulus m) b q →
      ‖primeSum P m X‖ ≤ K *
        (Real.exp (Real.log (X : ℝ) - Real.log (q : ℝ) / 2) +
         Real.exp ((4 / 5 : ℝ) * Real.log (X : ℝ)) +
         Real.exp ((Real.log (X : ℝ) + Real.log (q : ℝ)) / 2)) *
        (Real.log (2 * (X : ℝ))) ^ (4 : ℕ))
    (m t : ℕ) (R : GapRow)
    (H : RowConditions (P.numerator m) (P.modulus m) m t R)
    (e : ℝ) (he : 0 ≤ e)
    (hrate : Real.log 2 ≤ 200 * e * (t : ℝ)) :
    MinorArcAt P m (3 * K * Real.exp (e * (m : ℝ))) := by
  intro X hX hXp
  obtain ⟨b, q, ha, hupper, hlower⟩ :=
    rowReadout (P.numerator m) (P.modulus m) m t R H e he hrate X hX hXp
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by
    exact_mod_cast ((by decide : 1 ≤ (2 : ℕ)).trans hX)
  have hXpos : 0 < (X : ℝ) := zero_lt_one.trans_le hX1
  have hlogX := Real.log_nonneg hX1
  have hEM : 0 ≤ e * (m : ℝ) := mul_nonneg he (Nat.cast_nonneg m)
  let T : ℝ := Real.exp (e * (m : ℝ)) *
    Real.rpow (X : ℝ) (1 - saving)
  have hT : T = Real.exp (e * (m : ℝ) + (399 / 400 : ℝ) * Real.log (X : ℝ)) := by
    dsimp only [T]
    have hp : Real.rpow (X : ℝ) (1 - saving) =
        Real.exp (Real.log (X : ℝ) * (1 - saving)) :=
      Real.rpow_def_of_pos hXpos (1 - saving)
    rw [hp, ← Real.exp_add]
    congr 1
    unfold saving
    ring
  have h₁ : Real.exp (Real.log (X : ℝ) - Real.log (q : ℝ) / 2) ≤ T := by
    rw [hT]
    exact Real.exp_le_exp.mpr (by linarith only [hlower])
  have h₂ : Real.exp ((4 / 5 : ℝ) * Real.log (X : ℝ)) ≤ T := by
    rw [hT]
    exact Real.exp_le_exp.mpr (by linarith only [hlogX, hEM])
  have h₃ : Real.exp ((Real.log (X : ℝ) + Real.log (q : ℝ)) / 2) ≤ T := by
    rw [hT]
    exact Real.exp_le_exp.mpr (by linarith only [hupper, hlogX, hEM])
  have hL : 0 ≤ (Real.log (2 * (X : ℝ))) ^ (4 : ℕ) := by positivity
  calc
    ‖primeSum P m X‖ ≤ K *
        (Real.exp (Real.log (X : ℝ) - Real.log (q : ℝ) / 2) +
         Real.exp ((4 / 5 : ℝ) * Real.log (X : ℝ)) +
         Real.exp ((Real.log (X : ℝ) + Real.log (q : ℝ)) / 2)) *
        (Real.log (2 * (X : ℝ))) ^ (4 : ℕ) := V m X b q hX ha
    _ ≤ K * (3 * T) * (Real.log (2 * (X : ℝ))) ^ (4 : ℕ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith only [h₁, h₂, h₃]) hK.le) hL
    _ = (3 * K * Real.exp (e * (m : ℝ))) *
        Real.rpow (X : ℝ) (1 - saving) *
        (Real.log (2 * (X : ℝ))) ^ (4 : ℕ) := by
      dsimp only [T]
      ring

/-- OPEN cofinal family of finite checked rows on the actual phase.
A single successful finite row does not establish this proposition. -/
def CofinalGapTest (P : PhaseData 3) : Prop :=
  ∀ t : ℕ, 0 < t → ∀ N : ℕ, ∃ (m : ℕ) (R : GapRow), N ≤ m ∧
    finiteGapCheck (P.numerator m) (P.modulus m) m t R = true

private theorem minorArcAt_mono (P : PhaseData 3) (m : ℕ) {B D : ℝ}
    (hBD : B ≤ D) (H : MinorArcAt P m B) : MinorArcAt P m D := by
  intro X hX hXp
  exact (H X hX hXp).trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hBD
        (Real.rpow_nonneg (Nat.cast_nonneg X) _))
      (by positivity))

/-- The full quantifier-preserving transfer. Choose an integer t large
enough for half of epsilon, then a cofinal certified row beyond the
threshold absorbing the uniform Vaughan constant into the other half. -/
theorem ZETA7_DISCRETE_SEED_CERTIFICATE
    (P : PhaseData 3) (V : VaughanInput P) (G : CofinalGapTest P) :
    AHVRPNT_ZETA7_POSITIVE_MINOR_ARC_SAVING P := by
  obtain ⟨K, hK, hV⟩ := V
  intro ε hε N
  let e : ℝ := ε / 2
  have he : 0 < e := half_pos hε
  obtain ⟨j, hj⟩ := exists_nat_gt (Real.log 2 / (200 * e))
  let t : ℕ := max 1 j
  have ht : 0 < t := by
    have h : 1 ≤ t := le_max_left 1 j
    omega
  have hjt : (j : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (show j ≤ t from le_max_right 1 j)
  have hden : 0 < 200 * e := mul_pos (by norm_num) he
  have hrate : Real.log 2 ≤ 200 * e * (t : ℝ) := by
    have h := (div_lt_iff₀ hden).mp (lt_of_lt_of_le hj hjt)
    calc
      _ ≤ (t : ℝ) * (200 * e) := h.le
      _ = _ := by ring
  have h3K : 0 < 3 * K := mul_pos (by norm_num) hK
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.log (3 * K) / e)
  obtain ⟨m, R, hm, hcheck⟩ := G t ht (max N M)
  have hmN : N ≤ m := (le_max_left N M).trans hm
  have hmM : M ≤ m := (le_max_right N M).trans hm
  have hmR : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmM
  have hconst : Real.log (3 * K) ≤ e * (m : ℝ) := by
    have h := (div_lt_iff₀ he).mp (lt_of_lt_of_le hM hmR)
    simpa only [mul_comm] using h.le
  have hrow := (finiteGapCheck_iff (P.numerator m) (P.modulus m) m t R).mp hcheck
  have hminor := row_to_minorArc P K hK hV m t R hrow e he.le hrate
  have hbound : 3 * K * Real.exp (e * (m : ℝ)) ≤ Real.exp (ε * (m : ℝ)) := by
    rw [← Real.exp_log h3K, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    dsimp only [e] at hconst ⊢
    linarith only [hconst]
  exact ⟨m, hmN, minorArcAt_mono P m hbound hminor⟩

/-- Exact connection to the previously compiled seed-validity predicate.
VaughanInput is an explicit classical theorem provider and CofinalGapTest
is the remaining arithmetic certificate. -/
theorem proofOfValidity (V : VaughanInput selectedPhase)
    (G : CofinalGapTest selectedPhase) : ValidSeed selectedSeed :=
  selectedSeed_valid_iff.mpr (ZETA7_DISCRETE_SEED_CERTIFICATE selectedPhase V G)

theorem ZETA7_REALIZATION_FROM_DISCRETE_CERTIFICATE
    (V : VaughanInput selectedPhase) (G : CofinalGapTest selectedPhase) :
    Nonempty AdmissibleRealization :=
  ⟨⟨selectedSeed, proofOfValidity V G⟩⟩

theorem ZETA7_FROM_DISCRETE_CERTIFICATE
    (V : VaughanInput selectedPhase) (G : CofinalGapTest selectedPhase) :
    Irrational (oddZeta 3) :=
  ZETA7_SINGLE_SEED_WITNESSED_CLOSURE
    (ZETA7_REALIZATION_FROM_DISCRETE_CERTIFICATE V G)

end
end AttackOnZeta.Zeta7DiscreteSeed
