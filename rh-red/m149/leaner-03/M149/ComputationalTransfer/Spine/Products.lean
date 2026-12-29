import M149.Search
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import M149.ComputationalTransfer.Spine.Clock

/-!
Only the argument of the right product changes. All comparisons in this file
are natural-number comparisons. The proof of detection uses the factor 3.
-/
set_option autoImplicit false

namespace M149.ComputationalTransfer

def cappedB (P : ℕ → Bool) (q n : ℕ) : ℕ :=
  U q (cap P (n * (n + q))) ^ 4

def Checks (P : ℕ → Bool) : Prop :=
  ∀ q n : ℕ, Admissible q n → A q n ≤ cappedB P q n

/-- Executable comparison for a supplied pair. The domain guard is separate. -/
def test (P : ℕ → Bool) (q n : ℕ) : Bool :=
  decide (A q n ≤ cappedB P q n)

theorem checks_iff_test (P : ℕ → Bool) :
    Checks P ↔ ∀ q n : ℕ, Admissible q n → test P q n = true := by
  simp only [Checks, test, decide_eq_true_eq]

theorem u_pos (q t : ℕ) : 0 < U q t := by
  unfold U
  exact Finset.prod_pos fun _ _ => pow_pos (Nat.succ_pos _) _

/-- Add any number of terms with truncated exponent zero. -/
private theorem extend_U (q T t : ℕ) (h : T ≤ t) :
    U q T = ∏ j ∈ (Finset.Icc 1 t).filter (fun j => Nat.Prime (q*j+1)),
      (q*j+1)^(T-j) := by
  unfold U
  apply Finset.prod_subset
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨hj.1.1, hj.1.2.trans h⟩, hj.2⟩
  · intro j hj hnot
    simp only [Finset.mem_filter, Finset.mem_Icc] at hj hnot
    have hjT : T < j := lt_of_not_ge fun hle => hnot ⟨⟨hj.1.1, hle⟩, hj.2⟩
    rw [Nat.sub_eq_zero_of_le hjT.le, pow_zero]

/-- At modulus two, j = 1 contributes the prime 3. This also covers T = 0. -/
theorem fourfold_lt (T t : ℕ) (ht : 2 ≤ t) (h : 4*T ≤ t) :
    U 2 T ^ 4 < U 2 t := by
  rw [extend_U 2 T t (by omega), ← Finset.prod_pow]
  unfold U
  apply Finset.prod_lt_prod
  · intro j _
    exact pow_pos (pow_pos (Nat.succ_pos _) _) _
  · intro j _
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  · refine ⟨1, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, by decide⟩
    · rw [← pow_mul]
      exact Nat.pow_lt_pow_of_lt (by decide) (by omega)

/-- Once the clock is frozen, a quadratic index bound guarantees rejection. -/
theorem reject_after {P : ℕ → Bool} {T : ℕ}
    (hT : ∀ t : ℕ, T ≤ t → cap P t = T) (n : ℕ) (hn : 2*T+1 ≤ n^2) :
    cappedB P 2 n < A 2 n := by
  have ht : T ≤ n * (n + 2) := by
    rw [Nat.mul_add, ← sq]
    omega
  unfold cappedB A
  rw [hT _ ht]
  exact fourfold_lt T _ (by omega) (by omega)

/-- A specified first counterexample gives an explicit rejection in every
large enough modulus-two comparison, including the first-index edge case. -/
theorem reject_after_first {P : ℕ → Bool} {T : ℕ} (hT : P T = false)
    (hp : ∀ k, k < T → P k = true) (n : ℕ) (hn : 2*T+1 ≤ n^2) :
    cappedB P 2 n < A 2 n :=
  reject_after (T := T) (P := P)
    (fun t ht => (cap_eq_min_of_first hT hp t).trans (min_eq_right ht)) n hn

theorem checks_force_all {P : ℕ → Bool} (h : Checks P) : ∀ k, P k = true := by
  by_contra hn
  obtain ⟨T, hT⟩ := cap_stable hn
  let n := 2 * (T + 1)
  have ha : Admissible 2 n := by unfold Admissible n; omega
  have hb : 2*T + 1 ≤ n^2 := by
    unfold n
    nlinarith
  exact (not_lt_of_ge (h 2 n ha)) (reject_after hT n hb)

theorem checks_iff_comparisons (P : ℕ → Bool) :
    Checks P ↔ M149.Comparisons ∧ ∀ k, P k = true := by
  constructor
  · intro hc
    have hp := checks_force_all hc
    refine ⟨?_, hp⟩
    intro q n ha
    simpa only [cappedB, cap_of_all hp, M149.B] using hc q n ha
  · rintro ⟨hc, hp⟩ q n ha
    simpa only [cappedB, cap_of_all hp, M149.B] using hc q n ha

end M149.ComputationalTransfer
