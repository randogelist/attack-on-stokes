import FRONTIER10C.Spine.Statements

/-! E07. Separate coefficient congruence, the support bound and the norm estimate. -/
set_option autoImplicit false

namespace FRONTIER10C
namespace Truncation

def Bound (H : Series) (D : ℕ) : Prop :=
  ∀ m : ℕ, D < m → PowerSeries.coeff m H = 0

theorem scalar (c : ℚ) : Bound (algebraMap ℚ Series c) 0 := by
  intro m hm
  rw [← PowerSeries.C_eq_algebraMap, PowerSeries.coeff_C_of_ne_zero hm.ne']

theorem mul {A B : Series} {a b : ℕ} (ha : Bound A a) (hb : Bound B b) :
    Bound (A * B) (a+b) := by
  intro m hm
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  have he : p.1 + p.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h : a < p.1
  · rw [ha p.1 h, zero_mul]
  · rw [hb p.2 (by omega), mul_zero]

theorem pow_bound {A : Series} {B : ℕ} (ha : Bound A B) (k : ℕ) :
    Bound (A ^ k) (k * B) := by
  induction k with
  | zero => simpa only [map_one, pow_zero, zero_mul] using scalar 1
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact mul ih ha

theorem product_bound {ι : Type} (f : ι → Series) (d : ι → ℕ) (B : ℕ)
    (hf : ∀ i, Bound (f i) B) (s : Finset ι) :
    Bound (∏ i ∈ s, f i ^ d i) ((∑ i ∈ s, d i) * B) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty, Finset.sum_empty, zero_mul, map_one] using scalar 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.add_mul]
    exact mul (pow_bound (hf i) (d i)) ih

theorem substitution_bound {ι : Type} (f : ι → Series) (B : ℕ)
    (hf : ∀ i, Bound (f i) B) (P : MvPolynomial ι ℚ) :
    Bound (MvPolynomial.aeval f P) (P.totalDegree * B) := by
  classical
  intro m hm
  rw [MvPolynomial.as_sum P, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d hd
  rw [MvPolynomial.aeval_monomial]
  have h := mul (scalar (MvPolynomial.coeff d P))
    (product_bound f (fun i => d i) B hf d.support)
  refine h m ?_
  rw [zero_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right B (MvPolynomial.le_totalDegree hd)) hm

/-- Substitution respects equality of the first M coefficients, without a degree bound. -/
theorem coeff_congr {ι : Type} (f g : ι → Series) (M : ℕ)
    (hf : ∀ i m, m < M → PowerSeries.coeff m (f i) = PowerSeries.coeff m (g i))
    (P : MvPolynomial ι ℚ) :
    ∀ m, m < M → PowerSeries.coeff m (MvPolynomial.aeval f P) =
      PowerSeries.coeff m (MvPolynomial.aeval g P) := by
  induction P using MvPolynomial.induction_on with
  | C a => intro m _; rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C]
  | add p q hp hq =>
    intro m hm
    simp only [map_add, hp m hm, hq m hm]
  | mul_X p i hp =>
    intro m hm
    simp only [map_mul, MvPolynomial.aeval_X, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have he : a.1 + a.2 = m := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
    rw [hp a.1 (by omega), hf i a.2 (by omega)]

theorem low_jet_bound (n : ℕ) (i : Coord) :
    Bound (low n (jet i)) (Nat.factorial (2 ^ n - 1)) := by
  intro m hm
  rw [low, PowerSeries.coeff_mk]
  by_cases hc : m < cutoff n
  · rw [if_pos hc, jet, PowerSeries.coeff_mk, jetCoeff]
    apply Finset.sum_eq_zero
    intro d _
    apply if_neg
    intro he
    have hk : key i.1 (d+1) < 2 ^ n := by
      by_contra! h
      have hh : cutoff n ≤ marker i.1 (d+1) := Nat.factorial_le h
      exact (not_le_of_gt hc) (he ▸ hh)
    have hle : marker i.1 (d+1) ≤ Nat.factorial (2 ^ n - 1) :=
      Nat.factorial_le (Nat.le_sub_one_of_lt hk)
    exact (not_le_of_gt hm) (he ▸ hle)
  · rw [if_neg hc]

theorem low_substitution (P : Poly) (n : ℕ) (hd : P.totalDegree < 2 ^ n) :
    low n (expand P) = MvPolynomial.aeval (fun i => low n (jet i)) P := by
  apply PowerSeries.ext
  intro m
  rw [low, PowerSeries.coeff_mk]
  by_cases hm : m < cutoff n
  · rw [if_pos hm]
    refine coeff_congr jet (fun i => low n (jet i)) (cutoff n) ?_ P m hm
    intro i k hk
    rw [low, PowerSeries.coeff_mk, if_pos hk]
  · rw [if_neg hm]
    exact (substitution_bound _ _ (low_jet_bound n) P m
      (lt_of_lt_of_le (degree_below_cutoff hd) (le_of_not_gt hm))).symm

end Truncation

/-- Arithmetic input only. It also covers mixed algebraic points. -/
def PrefixLowerBound : Prop :=
  ∀ (s : ℕ) (P : MvPolynomial (Fin s) ℚ) (u : Fin s → Coord) (t : Fin s → Point),
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      let y : ℝ := MvPolynomial.aeval (fun i => prefixValue n (t i).val (u i)) P
      y ≠ 0 → Real.exp (-C * (Nat.factorial (2 ^ n - 1) : ℝ)) ≤ |y|

theorem e07_iff_lower_bound : E07 ↔ PrefixLowerBound :=
  ⟨fun h => h.2, fun h => ⟨fun P n _ hd => Truncation.low_substitution P n hd, h⟩⟩

end FRONTIER10C
