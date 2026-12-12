import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.NormCast

/-!
Elementary finite-field differencing for the exact degree-nine KINGS
principal coefficient. No Weil-bound axiom is used. Only convergence
to zero is needed by the previously checked centered-disk receiver.
-/
set_option autoImplicit false
noncomputable section
open Polynomial Finset Filter Topology
open scoped BigOperators ComplexConjugate Topology

namespace Zeta7GDMRH

def differencingBound (q : ℕ) : ℕ → ℝ
  | 0 => 0
  | d + 1 => Real.sqrt ((q : ℝ)⁻¹ + differencingBound q d)

theorem differencingBound_nonneg (q d : ℕ) :
    0 ≤ differencingBound q d := by
  cases d with
  | zero => exact le_rfl
  | succ d => exact Real.sqrt_nonneg _

theorem differencingBound_tendsto_zero (d : ℕ) :
    Tendsto (fun q : ℕ => differencingBound q d) atTop (𝓝 0) := by
  induction d with
  | zero => simpa [differencingBound] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  | succ d ih =>
      have hi : Tendsto (fun q : ℕ => (q : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hi.add ih)
      simpa [differencingBound, Function.comp_def] using hh

def differencePolynomial {q : ℕ} (P : (ZMod q)[X]) (h : ZMod q) :
    (ZMod q)[X] := Polynomial.taylor h P - P

def completeCharacterSum {q : ℕ} [NeZero q] (P : (ZMod q)[X]) : ℂ :=
  ∑ x : ZMod q, ZMod.stdAddChar (P.eval x)

theorem differencePolynomial_natDegree {q : ℕ} [Fact q.Prime]
    (P : (ZMod q)[X]) {d : ℕ} (hP : P.natDegree = d + 1)
    (hd : d + 1 < q) (h : ZMod q) (hh : h ≠ 0) :
    (differencePolynomial P h).natDegree = d := by
  have ht : (Polynomial.taylor h P).natDegree = d + 1 := by
    rw [Polynomial.natDegree_taylor, hP]
  have hle : (differencePolynomial P h).natDegree ≤ d := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    change (Polynomial.taylor h P - P).coeff i = 0
    rw [Polynomial.coeff_sub]
    by_cases he : i = d + 1
    · subst i
      rw [← hP, Polynomial.coeff_taylor_natDegree, Polynomial.coeff_natDegree, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega :
          (Polynomial.taylor h P).natDegree < i),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < i),
        sub_self]
  have hH : (Polynomial.hasseDeriv d P).natDegree < 2 := by
    have hu := Polynomial.natDegree_hasseDeriv_le P d
    omega
  have h0 : (Polynomial.hasseDeriv d P).coeff 0 = P.coeff d := by
    rw [Polynomial.hasseDeriv_coeff, zero_add, Nat.choose_self, Nat.cast_one, one_mul]
  have h1 : (Polynomial.hasseDeriv d P).coeff 1 =
      ((d + 1 : ℕ) : ZMod q) * P.coeff (d + 1) := by
    rw [Polynomial.hasseDeriv_coeff, Nat.add_comm 1 d, Nat.choose_succ_self_right]
  have heval : (Polynomial.hasseDeriv d P).eval h =
      P.coeff d + (((d + 1 : ℕ) : ZMod q) * P.coeff (d + 1)) * h := by
    rw [Polynomial.eval_eq_sum_range' hH]
    simp [Finset.sum_range_succ, h0, h1]
  have hcoeff : (differencePolynomial P h).coeff d =
      (((d + 1 : ℕ) : ZMod q) * P.coeff (d + 1)) * h := by
    unfold differencePolynomial
    rw [Polynomial.coeff_sub, Polynomial.taylor_coeff, heval]
    ring
  have hcast : ((d + 1 : ℕ) : ZMod q) ≠ 0 := by
    intro hz
    have hv := (ZMod.natCast_eq_zero_iff (d + 1) q).mp hz
    exact (not_le_of_gt hd) (Nat.le_of_dvd (by omega) hv)
  have hp0 : P ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hP
    omega
  have hp1 : P.coeff (d + 1) ≠ 0 := by
    rw [← hP, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hle
  rw [hcoeff]
  exact mul_ne_zero (mul_ne_zero hcast hp1) hh

theorem completeCharacterSum_linear_zero {q : ℕ} [NeZero q]
    (P : (ZMod q)[X]) (hP : P.natDegree = 1) :
    completeCharacterSum P = 0 := by
  classical
  have he (x : ZMod q) : P.eval x = P.coeff 0 + P.coeff 1 * x := by
    rw [Polynomial.eval_eq_sum_range' (by omega : P.natDegree < 2)]
    simp [Finset.sum_range_succ]
  have hp0 : P ≠ 0 := by
    intro hz
    rw [hz, Polynomial.natDegree_zero] at hP
    omega
  have h1 : P.coeff 1 ≠ 0 := by
    rw [← hP, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0
  unfold completeCharacterSum
  calc
    _ = ∑ x : ZMod q, ZMod.stdAddChar (P.coeff 0) *
        ZMod.stdAddChar (x * P.coeff 1) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [he, AddChar.map_add_eq_mul, mul_comm (P.coeff 1) x]
    _ = 0 := by
      rw [← Finset.mul_sum, AddChar.sum_mulShift (P.coeff 1)
        (ZMod.isPrimitive_stdAddChar q), if_neg h1]
      simp only [Nat.cast_zero, mul_zero]

theorem completeCharacterSum_square_identity {q : ℕ} [NeZero q]
    (P : (ZMod q)[X]) :
    completeCharacterSum P * conj (completeCharacterSum P) =
      ∑ h : ZMod q, completeCharacterSum (differencePolynomial P h) := by
  classical
  have hshift (x : ZMod q) :
      (∑ y : ZMod q, ZMod.stdAddChar (P.eval y - P.eval x)) =
        ∑ h : ZMod q, ZMod.stdAddChar (P.eval (x + h) - P.eval x) := by
    exact (Fintype.sum_bijective (fun h : ZMod q => x + h)
      (AddGroup.addLeft_bijective x) _ _ (fun h => rfl)).symm
  calc
    _ = ∑ y : ZMod q, ∑ x : ZMod q,
        ZMod.stdAddChar (P.eval y) * conj (ZMod.stdAddChar (P.eval x)) := by
      simp only [completeCharacterSum, map_sum, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = ∑ x : ZMod q, ∑ y : ZMod q,
        ZMod.stdAddChar (P.eval y - P.eval x) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    _ = ∑ x : ZMod q, ∑ h : ZMod q,
        ZMod.stdAddChar (P.eval (x + h) - P.eval x) :=
      Finset.sum_congr rfl (fun x _ => hshift x)
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [completeCharacterSum, differencePolynomial, Polynomial.eval_sub,
        Polynomial.taylor_eval]

theorem completeCharacterSum_square_bound {q : ℕ} [NeZero q]
    (P : (ZMod q)[X]) :
    ‖completeCharacterSum P‖ ^ 2 ≤
      ∑ h : ZMod q, ‖completeCharacterSum (differencePolynomial P h)‖ := by
  calc
    _ = ‖completeCharacterSum P * conj (completeCharacterSum P)‖ := by
      rw [norm_mul, RCLike.norm_conj, pow_two]
    _ = ‖∑ h : ZMod q, completeCharacterSum (differencePolynomial P h)‖ := by
      rw [completeCharacterSum_square_identity]
    _ ≤ _ := norm_sum_le _ _

/-- Fixed degree complete additive cancellation, proved by degree descent.
The weaker elementary bound, rather than a square-root Weil bound, suffices. -/
theorem completeCharacterSum_bound {q : ℕ} [NeZero q] [Fact q.Prime]
    (d : ℕ) (P : (ZMod q)[X]) (hP : P.natDegree = d + 1) (hd : d + 1 < q) :
    ‖completeCharacterSum P‖ ≤ (q : ℝ) * differencingBound q d := by
  classical
  have hq : 0 < (q : ℝ) := by
    exact_mod_cast (Fact.out : q.Prime).pos
  induction d generalizing P with
  | zero =>
      have hlin : P.natDegree = 1 := by simpa using hP
      simp [completeCharacterSum_linear_zero P hlin, differencingBound]
  | succ d ih =>
      have hW := differencingBound_nonneg q d
      have hterm (h : ZMod q) :
          ‖completeCharacterSum (differencePolynomial P h)‖ ≤
            (q : ℝ) * differencingBound q d + (if h = 0 then (q : ℝ) else 0) := by
        by_cases hz : h = 0
        · subst h
          have hzero : ‖completeCharacterSum (differencePolynomial P 0)‖ = (q : ℝ) := by
            simp [completeCharacterSum, differencePolynomial, Polynomial.taylor_zero,
              ZMod.card]
          rw [hzero, if_pos rfl]
          linarith [mul_nonneg hq.le hW]
        · rw [if_neg hz, add_zero]
          apply ih (differencePolynomial P h)
          · exact differencePolynomial_natDegree P hP hd h hz
          · omega
      have hsq : ‖completeCharacterSum P‖ ^ 2 ≤
          (q : ℝ) ^ 2 * differencingBound q d + (q : ℝ) := by
        calc
          _ ≤ ∑ h : ZMod q, ‖completeCharacterSum (differencePolynomial P h)‖ :=
            completeCharacterSum_square_bound P
          _ ≤ ∑ h : ZMod q, ((q : ℝ) * differencingBound q d +
                (if h = 0 then (q : ℝ) else 0)) :=
            Finset.sum_le_sum (fun h _ => hterm h)
          _ = _ := by
            simp [Finset.sum_add_distrib, ZMod.card, nsmul_eq_mul, pow_two, mul_assoc]
      have hright : ((q : ℝ) * differencingBound q (d + 1)) ^ 2 =
          (q : ℝ) ^ 2 * differencingBound q d + (q : ℝ) := by
        rw [mul_pow, differencingBound, Real.sq_sqrt (add_nonneg (inv_nonneg.mpr hq.le) hW)]
        field_simp [hq.ne'] <;> ring
      apply (sq_le_sq₀ (norm_nonneg _)
        (mul_nonneg hq.le (differencingBound_nonneg q (d + 1)))).mp
      rw [hright]
      exact hsq

def kingsFieldPolynomial {q : ℕ} (a : ZMod q) : (ZMod q)[X] :=
  Polynomial.C a * (Polynomial.X ^ 8 * (Polynomial.X - 1))

theorem kingsFieldPolynomial_degree {q : ℕ} [Fact q.Prime] (a : ZMod q)
    (ha : a ≠ 0) : (kingsFieldPolynomial a).natDegree = 9 := by
  have h8 : (Polynomial.C a * (Polynomial.X : (ZMod q)[X]) ^ 8).natDegree = 8 :=
    Polynomial.natDegree_C_mul_X_pow 8 a ha
  have h9 : (Polynomial.C a * (Polynomial.X : (ZMod q)[X]) ^ 9).natDegree = 9 :=
    Polynomial.natDegree_C_mul_X_pow 9 a ha
  have he : kingsFieldPolynomial a =
      Polynomial.C a * Polynomial.X ^ 9 - Polynomial.C a * Polynomial.X ^ 8 := by
    unfold kingsFieldPolynomial
    ring
  rw [he, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by omega :
    (Polynomial.C a * (Polynomial.X : (ZMod q)[X]) ^ 8).natDegree <
      (Polynomial.C a * (Polynomial.X : (ZMod q)[X]) ^ 9).natDegree)]
  exact h9

def kingsPrincipalResidue {q : ℕ} [NeZero q] (a : ZMod q) : ℂ :=
  (completeCharacterSum (kingsFieldPolynomial a) - 1) / ((q : ℂ) - 1)

/-- The omitted zero term is precisely one, so this is the nonzero-residue sum,
normalized by q-1, not the average over the entire finite field. -/
theorem kingsPrincipalResidue_eq_nonzeroSum {q : ℕ} [NeZero q] (a : ZMod q) :
    kingsPrincipalResidue a =
      (∑ x ∈ (Finset.univ : Finset (ZMod q)).erase 0,
        ZMod.stdAddChar ((kingsFieldPolynomial a).eval x)) / ((q : ℂ) - 1) := by
  classical
  have hz : ZMod.stdAddChar ((kingsFieldPolynomial a).eval 0) = 1 := by
    simp [kingsFieldPolynomial]
  have h := Finset.sum_erase_add (Finset.univ : Finset (ZMod q))
    (fun x => ZMod.stdAddChar ((kingsFieldPolynomial a).eval x))
    (Finset.mem_univ (0 : ZMod q))
  change (∑ x ∈ (Finset.univ : Finset (ZMod q)).erase 0,
      ZMod.stdAddChar ((kingsFieldPolynomial a).eval x)) +
      ZMod.stdAddChar ((kingsFieldPolynomial a).eval 0) =
      completeCharacterSum (kingsFieldPolynomial a) at h
  rw [hz] at h
  rw [kingsPrincipalResidue, ← h, add_sub_cancel_right]

theorem kingsPrincipalResidue_bound {q : ℕ} [NeZero q] [Fact q.Prime]
    (a : ZMod q) (ha : a ≠ 0) (hq9 : 9 < q) :
    ‖kingsPrincipalResidue a‖ ≤
      2 * (differencingBound q 8 + (q : ℝ)⁻¹) := by
  have hq : 0 < (q : ℝ) := by exact_mod_cast (Fact.out : q.Prime).pos
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  have hq1 : 0 < (q : ℝ) - 1 := by linarith
  have hW := differencingBound_nonneg q 8
  have hs := completeCharacterSum_bound (q := q) 8 (kingsFieldPolynomial a)
    (by simpa using kingsFieldPolynomial_degree a ha) (by omega)
  have hnum := norm_sub_le (completeCharacterSum (kingsFieldPolynomial a)) (1 : ℂ)
  rw [norm_one] at hnum
  have hden : ‖(q : ℂ) - 1‖ = (q : ℝ) - 1 := by
    have he : (q : ℂ) - 1 = (((q : ℝ) - 1 : ℝ) : ℂ) := by
      simp
    rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq1.le]
  have hratio : (q : ℝ) / ((q : ℝ) - 1) ≤ 2 :=
    (div_le_iff₀ hq1).mpr (by linarith)
  unfold kingsPrincipalResidue
  rw [norm_div, hden]
  calc
    _ ≤ ((q : ℝ) * differencingBound q 8 + 1) / ((q : ℝ) - 1) :=
      div_le_div_of_nonneg_right (by linarith) hq1.le
    _ = ((q : ℝ) / ((q : ℝ) - 1)) * (differencingBound q 8 + (q : ℝ)⁻¹) := by
      field_simp [hq.ne', hq1.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio
      (add_nonneg hW (inv_nonneg.mpr hq.le))

def kingsPrincipalResidueSequence (q : ℕ → ℕ) (hp : ∀ j, (q j).Prime)
    (a : ∀ j, ZMod (q j)) (j : ℕ) : ℂ :=
  letI : NeZero (q j) := ⟨(hp j).ne_zero⟩
  kingsPrincipalResidue (a j)

/-- No additional arithmetic axiom: every cofinal prime sequence and nonzero
residue sequence has vanishing KINGS principal coefficient. -/
theorem kingsPrincipalResidueSequence_tendsto_zero
    (q : ℕ → ℕ) (hp : ∀ j, (q j).Prime) (a : ∀ j, ZMod (q j))
    (hq : Tendsto q atTop atTop) (ha : ∀ j, a j ≠ 0) :
    Tendsto (kingsPrincipalResidueSequence q hp a) atTop (𝓝 0) := by
  have hw := (differencingBound_tendsto_zero 8).comp hq
  have hi : Tendsto (fun j => (q j : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).comp hq
  have hlim : Tendsto (fun j => 2 * (differencingBound (q j) 8 + (q j : ℝ)⁻¹))
      atTop (𝓝 0) := by
    simpa [Function.comp_def] using (hw.add hi).const_mul (2 : ℝ)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall (fun j => norm_nonneg _)) ?_ hlim
  have hbig : ∀ᶠ j in atTop, 9 < q j := hq.eventually (eventually_gt_atTop 9)
  filter_upwards [hbig] with j hj
  letI : NeZero (q j) := ⟨(hp j).ne_zero⟩
  letI : Fact (q j).Prime := ⟨hp j⟩
  exact kingsPrincipalResidue_bound (a j) (ha j) hj

end Zeta7GDMRH
