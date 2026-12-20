import AttackOnTPC.RHTPC.Spine.AbelCoefficient
import AttackOnTPC.RHTPC.Spine.Divisors
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Absolute convergence of the odd Möbius series

Gauss's totient sum and divisibility of totients give d ≤ τ(d) φ(d).
Each ordered factorization d = ab therefore contributes at most one copy
of (ab)^(-1-s) to a majorant. Different d have disjoint sets of pairs.
-/

set_option autoImplicit false
noncomputable section

namespace AttackOnTPC.RHTPC

def oddTerm (s : ℝ) (d : ℕ) : ℝ :=
  if Odd d then mob d / (Nat.totient d : ℝ) * (d : ℝ)^(-s) else 0

theorem oddTerm_mult (s : ℝ) {a b : ℕ} (h : Nat.Coprime a b) :
    oddTerm s (a*b) = oddTerm s a * oddTerm s b := by
  by_cases ha : Odd a
  · by_cases hb : Odd b
    · have hmob : mob (a*b) = mob a * mob b := by
        unfold mob
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime h, Int.cast_mul]
      have hab := Nat.odd_mul.mpr ⟨ha, hb⟩
      simp only [oddTerm, if_pos hab, if_pos ha, if_pos hb, hmob, Nat.totient_mul h,
        Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg a) (Nat.cast_nonneg b)]
      rw [← div_mul_div_comm]
      ac_rfl
    · simp [oddTerm, Nat.odd_mul, hb]
  · simp [oddTerm, Nat.odd_mul, ha]

private theorem totient_count_bound {d : ℕ} (hd : 0 < d) :
    d ≤ d.divisorsAntidiagonal.card * Nat.totient d := by
  have hcard : d.divisors.card ≤ d.divisorsAntidiagonal.card := by
    rw [← Nat.image_fst_divisorsAntidiagonal]
    exact Finset.card_image_le
  calc
    d = ∑ j ∈ d.divisors, Nat.totient j := (Nat.sum_totient d).symm
    _ ≤ ∑ _j ∈ d.divisors, Nat.totient d := by
      refine Finset.sum_le_sum fun j hj => ?_
      exact Nat.le_of_dvd (Nat.totient_pos.mpr hd)
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hj))
    _ = d.divisors.card * Nat.totient d := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard

private def pairWeight (s : ℝ) (p : ℕ × ℕ) : ℝ :=
  (p.1 : ℝ)^(-s-1) * (p.2 : ℝ)^(-s-1)

private theorem pairWeight_nonneg (s : ℝ) (p : ℕ × ℕ) : 0 ≤ pairWeight s p := by
  unfold pairWeight
  positivity

private theorem oddTerm_majorant (s : ℝ) (d : ℕ) :
    ‖oddTerm s d‖ ≤ ∑ p ∈ d.divisorsAntidiagonal, pairWeight s p := by
  by_cases ho : Odd d
  · have hd : 0 < d := by
      obtain ⟨k, hk⟩ := ho
      omega
    have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
    have ht : 0 < (Nat.totient d : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hd)
    have hcount : (d : ℝ) ≤ (d.divisorsAntidiagonal.card : ℝ) * (Nat.totient d : ℝ) := by
      exact_mod_cast totient_count_bound hd
    have hq : |mob d| / (Nat.totient d : ℝ) ≤ (d.divisorsAntidiagonal.card : ℝ) / d := by
      apply (div_le_div_iff₀ ht hd').mpr
      exact (mul_le_mul_of_nonneg_right (divisor_abs_mob d) hd'.le).trans
        ((one_mul (d : ℝ)).le.trans hcount)
    have hr : 0 ≤ (d : ℝ)^(-s) := Real.rpow_nonneg hd'.le _
    calc
      _ = |mob d| / (Nat.totient d : ℝ) * (d : ℝ)^(-s) := by
        rw [oddTerm, if_pos ho, Real.norm_eq_abs, abs_mul, abs_div, abs_of_pos ht,
          abs_of_nonneg hr]
      _ ≤ (d.divisorsAntidiagonal.card : ℝ) / d * (d : ℝ)^(-s) :=
        mul_le_mul_of_nonneg_right hq hr
      _ = ∑ _p ∈ d.divisorsAntidiagonal, (d : ℝ)^(-s-1) := by
        rw [Finset.sum_const, nsmul_eq_mul, Real.rpow_sub_one hd'.ne']
        ring
      _ = _ := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [pairWeight, ← Real.mul_rpow (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2),
          ← Nat.cast_mul, (Nat.mem_divisorsAntidiagonal.mp hp).1]
  · rw [oddTerm, if_neg ho, norm_zero]
    exact Finset.sum_nonneg fun p _ => pairWeight_nonneg s p

theorem oddTerm_summable {s : ℝ} (hs : 0 < s) : Summable (oddTerm s) := by
  have hp : Summable (fun a : ℕ => (a : ℝ)^(-s-1)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have hpairs : Summable (pairWeight s) :=
    summable_mul_of_summable_norm (f := fun a : ℕ => (a : ℝ)^(-s-1))
      (g := fun b : ℕ => (b : ℝ)^(-s-1)) hp.norm hp.norm
  apply Summable.of_norm
  refine summable_of_sum_le (c := ∑' p : ℕ × ℕ, pairWeight s p)
    (fun d => norm_nonneg (oddTerm s d)) ?_
  intro t
  have hdis : Set.PairwiseDisjoint (↑t : Set ℕ) Nat.divisorsAntidiagonal := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr fun p ha hb => ?_
    exact hab ((Nat.mem_divisorsAntidiagonal.mp ha).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hb).1)
  calc
    _ ≤ ∑ d ∈ t, ∑ p ∈ d.divisorsAntidiagonal, pairWeight s p :=
      Finset.sum_le_sum fun d _ => oddTerm_majorant s d
    _ = ∑ p ∈ t.biUnion Nat.divisorsAntidiagonal, pairWeight s p := by
      rw [Finset.sum_biUnion hdis]
    _ ≤ _ := hpairs.sum_le_tsum _ (fun p _ => pairWeight_nonneg s p)

end AttackOnTPC.RHTPC
