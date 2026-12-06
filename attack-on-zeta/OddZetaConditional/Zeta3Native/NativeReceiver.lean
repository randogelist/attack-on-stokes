import OddZetaConditional.Zeta3Native.BeukersReplay
import OddZetaConditional.Zeta3Native.IntegerForms
import OddZetaConditional.Zeta3Native.NativeLCMArithmetic
import Mathlib.Analysis.Complex.Exponential

/-!
# Native zeta-three receiver with cofinal denominator control

The retained Beukers endpoints are supplied by their source proofs. The only
arithmetic input to the concrete irrationality receiver is a cubic denominator
bound at arbitrarily large natural indices. A uniform eventual bound is a
sufficient specialization, but is not required by the receiver.

The exponential denominator base is any nonnegative real number below 24,
matching the retained integral estimate. The base-21 endpoint remains available.
This module imports neither StrongPNTEnvelope nor the old mixed-provider Spine,
and declares no project axiom.
-/

set_option autoImplicit false
noncomputable section

open Filter Topology

namespace Zeta3Native.NativeReceiver

/-- Good denominator indices occur beyond every prescribed natural cutoff. -/
def CofinalDenominatorBound (a : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (denominator n : ℝ) ^ 3 ≤ a ^ n

/-- An eventual all-index bound is a convenient sufficient input. -/
def EventualDenominatorBound (a : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, (denominator n : ℝ) ^ 3 ≤ a ^ n

/-- The literal denominator-cleared Beukers form. -/
def clearedForm (n : ℕ) : ℝ :=
  (denominator n : ℝ) ^ 3 * beukersIntegral n

/-- Integer discreteness needs geometric smallness only at cofinal indices. -/
theorem irrational_of_cofinally_geometric_integer_forms
    (x : ℝ) (L : ℕ → ℝ) (C q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hpositive : ∀ n : ℕ, 0 < L n)
    (hinteger : ∀ n : ℕ, ∃ A B : ℤ,
      L n = (A : ℝ) * x + (B : ℝ))
    (hupper : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ L n ≤ C * q ^ n) :
    Irrational x := by
  apply irrational_of_positive_small_integer_forms x L hpositive hinteger
  intro ε hε
  have hlim : Tendsto (fun n : ℕ => C * q ^ n) atTop (𝓝 (0 : ℝ)) := by
    simpa using
      ((tendsto_const_nhds (x := C)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1))
  have hsmall : ∀ᶠ n : ℕ in atTop, C * q ^ n < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsmall
  obtain ⟨n, hNn, hn⟩ := hupper N
  exact ⟨n, hn.trans_lt (hN n hNn)⟩

theorem clearedForm_pos (hB : RetainedBeukersEndpoints) (n : ℕ) :
    0 < clearedForm n := by
  have hd : 0 < (denominator n : ℝ) := by
    exact_mod_cast (denominator_pos n)
  exact mul_pos (pow_pos hd 3) (hB.positive n)

/-- The witnesses come from the retained integrality proof. -/
theorem clearedForm_integer_linear (hB : RetainedBeukersEndpoints) (n : ℕ) :
    ∃ A B : ℤ, clearedForm n = (A : ℝ) * zetaThree + (B : ℝ) :=
  hB.cleared_integer_linear_form n

/-- Each good denominator index gives the matching geometric bound. -/
theorem clearedForm_le_geometric_of_denominator
    (hB : RetainedBeukersEndpoints) {a : ℝ} (ha0 : 0 ≤ a) (n : ℕ)
    (hn : (denominator n : ℝ) ^ 3 ≤ a ^ n) :
    clearedForm n ≤ (2 * zetaThree) * (a / 24) ^ n := by
  calc
    clearedForm n = (denominator n : ℝ) ^ 3 * beukersIntegral n := rfl
    _ ≤ a ^ n * beukersIntegral n :=
      mul_le_mul_of_nonneg_right hn (hB.positive n).le
    _ ≤ a ^ n * ((2 * zetaThree) * (1 / 24 : ℝ) ^ n) :=
      mul_le_mul_of_nonneg_left (hB.upper_bound_normalized n) (pow_nonneg ha0 n)
    _ = (2 * zetaThree) * (a ^ n * (1 / 24 : ℝ) ^ n) := by ring
    _ = (2 * zetaThree) * (a * (1 / 24 : ℝ)) ^ n := by rw [mul_pow]
    _ = (2 * zetaThree) * (a / 24) ^ n := by rw [mul_one_div]

/-- Cofinal denominator bounds suffice for the complete retained receiver. -/
theorem irrational_of_beukers_and_cofinal_denominator
    (hB : RetainedBeukersEndpoints) {a : ℝ}
    (ha0 : 0 ≤ a) (ha24 : a < 24) (hD : CofinalDenominatorBound a) :
    Irrational zetaThree := by
  apply irrational_of_cofinally_geometric_integer_forms
    zetaThree clearedForm (2 * zetaThree) (a / 24)
    (div_nonneg ha0 (by norm_num))
    ((div_lt_iff₀ (show (0 : ℝ) < 24 by norm_num)).2
      (by simpa only [one_mul] using ha24))
    (clearedForm_pos hB) (clearedForm_integer_linear hB)
  intro N
  obtain ⟨n, hNn, hn⟩ := hD N
  exact ⟨n, hNn, clearedForm_le_geometric_of_denominator hB ha0 n hn⟩

/-- Concrete source-attached receiver; all Beukers facts are theorem bodies. -/
theorem irrational_of_cofinal_denominator {a : ℝ}
    (ha0 : 0 ≤ a) (ha24 : a < 24) (hD : CofinalDenominatorBound a) :
    Irrational zetaThree :=
  irrational_of_beukers_and_cofinal_denominator beukersEndpoints ha0 ha24 hD

/-- An eventual bound supplies cofinal good indices without selecting a subsequence. -/
theorem cofinalDenominatorBound_of_eventual {a : ℝ}
    (hD : EventualDenominatorBound a) : CofinalDenominatorBound a := by
  change ∀ᶠ n : ℕ in atTop, (denominator n : ℝ) ^ 3 ≤ a ^ n at hD
  intro N
  obtain ⟨n, hn, hNn⟩ := (hD.and (eventually_ge_atTop N)).exists
  exact ⟨n, hNn, hn⟩

/-- Generic eventual specialization, retaining any base below 24. -/
theorem irrational_of_eventual_denominator {a : ℝ}
    (ha0 : 0 ≤ a) (ha24 : a < 24) (hD : EventualDenominatorBound a) :
    Irrational zetaThree :=
  irrational_of_cofinal_denominator ha0 ha24 (cofinalDenominatorBound_of_eventual hD)

/-- The original 21/24 contraction now needs only cofinal denominator control. -/
theorem irrational_of_cofinal_twentyone_denominator
    (hD : CofinalDenominatorBound (21 : ℝ)) : Irrational zetaThree :=
  irrational_of_cofinal_denominator (by norm_num) (by norm_num) hD

/-- The all-index base-21 interface remains a direct specialization. -/
theorem irrational_of_eventual_twentyone_denominator
    (hD : EventualDenominatorBound (21 : ℝ)) : Irrational zetaThree :=
  irrational_of_eventual_denominator (by norm_num) (by norm_num) hD

/-- A cofinal finite prime-power budget transfers through the native LCM identity. -/
theorem cofinalDenominatorBound_of_psi_budget {a c : ℝ}
    (ha : 0 < a) (hbudget : 3 * c ≤ Real.log a)
    (hpsi : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      FiniteArithmetic.psi (n : ℝ) ≤ c * (n : ℝ)) :
    CofinalDenominatorBound a := by
  intro N
  obtain ⟨n, hNn, hn⟩ := hpsi N
  refine ⟨n, hNn, ?_⟩
  exact NativeLCMArithmetic.denominator_cube_le_pow_of_psi_budget n ha hbudget hn

/-- Real eventual psi budgets transfer to the parameterized denominator interface. -/
theorem eventualDenominatorBound_of_eventual_psi_budget {a c : ℝ}
    (ha : 0 < a) (hbudget : 3 * c ≤ Real.log a)
    (hpsi : ∀ᶠ x : ℝ in atTop, FiniteArithmetic.psi x ≤ c * x) :
    EventualDenominatorBound a := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hnat : ∀ᶠ n : ℕ in atTop,
      FiniteArithmetic.psi (n : ℝ) ≤ c * (n : ℝ) := hcast.eventually hpsi
  exact NativeLCMArithmetic.eventually_denominator_cube_le_pow_of_psi_budget
    ha hbudget hnat

/-- The eventual psi provider can feed the weaker cofinal receiver directly. -/
theorem cofinalDenominatorBound_of_eventual_psi_budget {a c : ℝ}
    (ha : 0 < a) (hbudget : 3 * c ≤ Real.log a)
    (hpsi : ∀ᶠ x : ℝ in atTop, FiniteArithmetic.psi x ≤ c * x) :
    CofinalDenominatorBound a :=
  cofinalDenominatorBound_of_eventual
    (eventualDenominatorBound_of_eventual_psi_budget ha hbudget hpsi)

/-- A certified numerical budget for the simple base-21 specialization. -/
theorem one_lt_log_twentyone_div_three :
    1 < Real.log (21 : ℝ) / 3 := by
  have he : Real.exp (1 : ℝ) ≤ (11 / 4 : ℝ) := by
    have h := Real.exp_bound' (x := (1 : ℝ)) (n := 2)
      (by norm_num) (by norm_num) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    exact h
  have hpow : (Real.exp 1) ^ 3 < (21 : ℝ) := by
    have hstep : (Real.exp 1) ^ 3 ≤ (11 / 4 : ℝ) ^ 3 := by
      apply pow_le_pow_left₀ (Real.exp_pos 1).le he
    exact hstep.trans_lt (by norm_num)
  have hexp : Real.exp (3 : ℝ) < (21 : ℝ) := by
    simpa only [Real.exp_one_pow, Nat.cast_ofNat] using hpow
  have hlog : (3 : ℝ) < Real.log (21 : ℝ) :=
    (Real.lt_log_iff_exp_lt (by norm_num)).2 hexp
  linarith

end Zeta3Native.NativeReceiver
