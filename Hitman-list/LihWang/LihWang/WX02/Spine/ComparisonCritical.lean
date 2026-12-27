import LihWang.WX02.Spine.Comparison
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Order.Compact

/-!
Divide the chord gap by both of its forced linear factors. For an order n
matrix it suffices to check this polynomial at the midpoint and at the
interior real roots of a polynomial of degree at most n − 3. The lower
endpoint is automatic by extending the matrix ray a little to the left.
-/

noncomputable section
namespace LihWang.WX02
open Finset
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- The polynomial quotient of the chord gap by t(1−t). -/
def chordQuot : Polynomial ℝ :=
  ∑ k ∈ range (n+1), ∑ j ∈ range (k-1),
    Polynomial.C (coeff A k) * Polynomial.X ^ j

theorem chordQuot_degree : (chordQuot A).natDegree ≤ n-2 := by
  unfold chordQuot
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have h₁ := mem_range.mp hk
  have h₂ := mem_range.mp hj
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (show j ≤ n-2 by omega)

/-- Counting multiplicities. If the derivative is identically zero its
root multiset is empty and the quotient is constant. -/
theorem critical_count : (chordQuot A).derivative.roots.card ≤ n-3 := by
  refine (Polynomial.card_roots' (chordQuot A).derivative).trans
    ((Polynomial.natDegree_derivative_le (chordQuot A)).trans ?_)
  have := chordQuot_degree A
  omega

private theorem truncate_line (t : ℝ) :
    line A t = ∑ k ∈ range (n+1), coeff A k * t ^ k := by
  rw [line_eq_sum]
  symm
  refine sum_subset (range_mono (by omega)) ?_
  intro k _ hk
  have hne : ¬ k < n+1 := fun h => hk (mem_range.mpr h)
  rw [coeff_vanish (support_order A) (show n < k by omega), zero_mul]

private theorem quotient_term (t a : ℝ) (k : ℕ) :
    (1-t) * (a * (0 : ℝ)^k) + t * (a * (1 : ℝ)^k) - a * t^k =
      t * (1-t) * ∑ j ∈ range (k-1), a * t^j := by
  cases k with
  | zero => simp <;> ring
  | succ k =>
    have h : (1-t) * (∑ j ∈ range k, a * t^j) = a * (1-t^k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, mul_add, ih, pow_succ]
        ring
    rw [Nat.succ_sub_one, mul_assoc t (1-t), h, zero_pow (Nat.succ_ne_zero _),
      one_pow, pow_succ]
    ring

theorem chordQuot_identity (t : ℝ) :
    (1-t) * d n + t * A.permanent - line A t = t * (1-t) * (chordQuot A).eval t := by
  rw [d, ← line_zero A, ← line_one A, truncate_line A 0, truncate_line A 1,
    truncate_line A t]
  simp only [chordQuot, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl (fun k _ => quotient_term t (coeff A k) k)

variable {A}

private theorem short_left_ds (hn : 1 ≤ n) (hA : DS A) {s : ℝ}
    (hl : -(1 / (n : ℝ)) < s) (hu : s < 0) : DS (blend A s) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hone : (∑ _i : Fin n, (1 : ℝ) / n) = 1 := by
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin, one_div,
      mul_inv_cancel₀ hn'.ne']
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hu' : A i j ≤ 1 := by
      rw [← hA.2.1 i]
      exact single_le_sum (f := fun k => A i k) (fun k _ => hA.1 i k) (mem_univ j)
    simp only [blend, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    change 0 ≤ (1-s) * (1 / (n : ℝ)) + s * A i j
    have h₁ := mul_le_mul_of_nonpos_left hu' hu.le
    have h₂ := mul_nonpos_of_nonpos_of_nonneg hu.le (one_div_pos.mpr hn').le
    linarith only [hl,h₁,h₂]
  · intro i
    have hr : (∑ j, J n i j) = 1 := hone
    simp only [blend, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      sum_add_distrib, ← mul_sum, hr, hA.2.1 i, mul_one, sub_add_cancel]
  · intro j
    have hc : (∑ i, J n i j) = 1 := hone
    simp only [blend, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      sum_add_distrib, ← mul_sum, hc, hA.2.2 j, mul_one, sub_add_cancel]

/-- At negative parameters the chord is below d, whereas the permanent
is above d. Thus the quotient is nonnegative up to and including zero. -/
theorem chordQuot_zero (hn : 1 ≤ n) (hA : DS A) : 0 ≤ (chordQuot A).eval 0 := by
  have hneg : -(1 / (n : ℝ)) < 0 := neg_neg_of_pos (one_div_pos.mpr (Nat.cast_pos.mpr hn))
  have hs : Set.Ioo (-(1 / (n : ℝ))) 0 ⊆ {s | 0 ≤ (chordQuot A).eval s} := by
    intro s h
    have hb : d n ≤ line A s := permanent_uniform_lower hn (short_left_ds hn hA h.1 h.2)
    have hle := mul_le_mul_of_nonpos_left (permanent_uniform_lower hn hA) h.2.le
    have he : s * (1-s) * (chordQuot A).eval s ≤ 0 := by
      rw [← chordQuot_identity]
      linarith only [hb,hle]
    change 0 ≤ (chordQuot A).eval s
    by_contra hq
    have hh := mul_neg_of_neg_of_pos h.2 (sub_pos.mpr (h.2.trans zero_lt_one))
    exact (not_lt_of_ge he) (mul_pos_of_neg_of_neg hh (lt_of_not_ge hq))
  have hc : Continuous (fun x : ℝ => (chordQuot A).eval x) :=
    continuous_iff_continuousAt.mpr (fun x => ((chordQuot A).hasDerivAt x).continuousAt)
  have he := closure_minimal hs (isClosed_le continuous_const hc)
  rw [closure_Ioo hneg.ne] at he
  exact he (show (0 : ℝ) ∈ Set.Icc (-(1 / (n : ℝ))) 0 from ⟨hneg.le,le_rfl⟩)

/-- An exact finite test for one matrix. -/
def CriticalTest (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  0 ≤ (chordQuot B).eval (1/2) ∧
  ∀ x ∈ (chordQuot B).derivative.roots, 0 < x → x < 1/2 → 0 ≤ (chordQuot B).eval x

theorem halfChord_iff_critical (hn : 1 ≤ n) (hA : DS A) :
    HalfChord A ↔ CriticalTest A := by
  constructor
  · intro h
    have hq (x : ℝ) (hx : 0 < x) (hu : x ≤ 1/2) : 0 ≤ (chordQuot A).eval x := by
      have hh := sub_nonneg.mpr (h x hx.le hu)
      rw [chordQuot_identity] at hh
      exact nonneg_of_mul_nonneg_right hh (mul_pos hx (by linarith only [hu]))
    exact ⟨hq _ (by norm_num) le_rfl, fun x _ hx hu => hq x hx hu.le⟩
  · rintro ⟨hmid,hcrit⟩ t ht hu
    apply sub_nonneg.mp
    rw [chordQuot_identity]
    refine mul_nonneg (mul_nonneg ht (by linarith only [hu])) ?_
    let p := chordQuot A
    have hc : Continuous (fun x : ℝ => p.eval x) :=
      continuous_iff_continuousAt.mpr (fun x => (p.hasDerivAt x).continuousAt)
    obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
      (show (Set.Icc (0 : ℝ) (1/2)).Nonempty from ⟨t,ht,hu⟩) hc.continuousOn
    have hxt : p.eval x ≤ p.eval t := isMinOn_iff.mp hmin t ⟨ht,hu⟩
    refine le_trans ?_ hxt
    rcases hx.1.eq_or_lt with he | hl
    · subst x
      exact chordQuot_zero hn hA
    rcases hx.2.eq_or_lt with he | hr
    · subst x
      exact hmid
    by_cases hz : p.derivative = 0
    · have he : p.eval x = p.eval (1/2) := by
        rw [Polynomial.eq_C_of_derivative_eq_zero hz, Polynomial.eval_C, Polynomial.eval_C]
      exact hmid.trans_eq he.symm
    have hloc := hmin.isLocalMin (Icc_mem_nhds hl hr)
    have hzero := hloc.hasDerivAt_eq_zero (p.hasDerivAt x)
    exact hcrit x ((Polynomial.mem_roots hz).mpr hzero) hl hr

def ResidualCritical : Prop :=
  ∀ (k : ℕ) (B : Matrix (Fin (k+1)) (Fin (k+1)) ℝ), 7 ≤ k+1 →
    DS B → Positive B → ¬ SixActive B → ¬ TwelveRange B → CriticalTest B

theorem comparisonInputs_iff_critical : ComparisonInputs ↔ ResidualCritical := by
  rw [comparisonInputs_iff_residual]
  constructor
  · intro h k B hk hB hp h6 h12
    exact (halfChord_iff_critical (Nat.succ_pos k) hB).mp (h k B hk hB hp h6 h12)
  · intro h k B hk hB hp h6 h12
    exact (halfChord_iff_critical (Nat.succ_pos k) hB).mpr (h k B hk hB hp h6 h12)

end LihWang.WX02
end
