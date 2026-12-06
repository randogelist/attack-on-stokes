import Frontdoor.FiniteCoverEdge

/-!
# FRONTDOOR: finite mixed-radix prefix separation

Every finite digit is strictly below its denominator ratio. Reducing the
prefix recurrence modulo that ratio recovers the last digit; cancellation
then recovers the preceding numerator. Induction therefore proves uniqueness
of every finite digit word from its integer prefix numerator.

Only finite-prefix injectivity is used here. No injectivity of the infinite
coding map or project research axiom is assumed. Native verification of this
prepared source is a separate evidence gate.
-/

noncomputable section

open scoped BigOperators

namespace NumberTheory.Frontdoor

theorem alphabet_mul_four_le_ratio (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    alphabet b s n * 4 ≤ ratio b n := by
  have hw : 4 ≤ weight b s n :=
    weight_ge_four_of_cutoff b s n (cubic_cutoff b hb n)
  calc
    alphabet b s n * 4 ≤ alphabet b s n * weight b s n :=
      Nat.mul_le_mul (le_refl _) hw
    _ ≤ ratio b n := Nat.div_mul_le_self _ _

theorem alphabet_lt_ratio (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    alphabet b s n < ratio b n := by
  have hfour := alphabet_mul_four_le_ratio b hb s n
  have htwo := alphabet_ge_two_of_cutoff b s n (cubic_cutoff b hb n)
  omega

theorem prefixDigitStream_lt_ratio_on_prefix
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) (d : PrefixDigits b s n)
    (j : ℕ) (hj : j < n) :
    prefixDigitStream b s n d j < ratio b j := by
  simp only [prefixDigitStream, dif_pos hj]
  exact (Nat.succ_le_of_lt (d ⟨j, hj⟩).isLt).trans_lt (alphabet_lt_ratio b hb s j)

/-- Mixed-radix uniqueness for arbitrary natural digit streams, under
only the strict radix bounds on the finite prefix in question. -/
theorem prefixNum_eq_imp_eq_before (b : ℕ) (c d : ℕ → ℕ) (n : ℕ)
    (hc : ∀ j : ℕ, j < n → c j < ratio b j)
    (hd : ∀ j : ℕ, j < n → d j < ratio b j)
    (he : prefixNum b c n = prefixNum b d n) :
    ∀ j : ℕ, j < n → c j = d j := by
  revert hc hd he
  induction n with
  | zero =>
    intro _ _ _ j hj
    omega
  | succ n ih =>
    intro hc hd he
    have hcn : c n < ratio b n := hc n (Nat.lt_succ_self n)
    have hdn : d n < ratio b n := hd n (Nat.lt_succ_self n)
    change ratio b n * prefixNum b c n + c n =
      ratio b n * prefixNum b d n + d n at he
    have hdigit : c n = d n := by
      have hmod := congrArg (fun x : ℕ => x % ratio b n) he
      simpa only [Nat.mul_add_mod_self_left,
        Nat.mod_eq_of_lt hcn, Nat.mod_eq_of_lt hdn] using hmod
    have hprod : ratio b n * prefixNum b c n = ratio b n * prefixNum b d n := by
      omega
    have hprev : prefixNum b c n = prefixNum b d n :=
      mul_left_cancel₀ (ne_of_gt (ratio_positive b n)) hprod
    have hbefore := ih
      (fun j hj => hc j (Nat.lt_trans hj (Nat.lt_succ_self n)))
      (fun j hj => hd j (Nat.lt_trans hj (Nat.lt_succ_self n))) hprev
    intro j hj
    by_cases hjn : j = n
    · simpa only [hjn] using hdigit
    · exact hbefore j (by omega)

def prefixNumerator (b : ℕ) (s : ℝ) (n : ℕ) (d : PrefixDigits b s n) : ℕ :=
  prefixNum b (prefixDigitStream b s n d) n

theorem prefixNumerator_clearing (b : ℕ) (s : ℝ) (n : ℕ)
    (d : PrefixDigits b s n) :
    (denom b n : ℝ) * finitePrefix b (prefixDigitStream b s n d) n =
      (prefixNumerator b s n d : ℝ) :=
  prefix_clearing b (prefixDigitStream b s n d) n

theorem prefixNumerator_injective (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    Function.Injective (prefixNumerator b s n) := by
  intro d e hde
  have hagree := prefixNum_eq_imp_eq_before b
    (prefixDigitStream b s n d) (prefixDigitStream b s n e) n
    (fun j hj => prefixDigitStream_lt_ratio_on_prefix b hb s n d j hj)
    (fun j hj => prefixDigitStream_lt_ratio_on_prefix b hb s n e j hj) hde
  funext j
  apply Fin.ext
  have hj := hagree j j.isLt
  have hvals : (d j).val + 1 = (e j).val + 1 := by
    simpa only [prefixDigitStream, dif_pos j.isLt] using hj
  omega

/-- Membership in the particular prefix interval selected by a code.
This is the form needed when relating product cylinders to real intervals. -/
theorem value_mem_prefixInterval_of_agreement
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1)
    (c : ℕ → ℕ) (hc : Admissible b s c) (n : ℕ) (d : PrefixDigits b s n)
    (hd : ∀ j : ℕ, j < n → prefixDigitStream b s n d j = c j) :
    value b c ∈ prefixInterval b s n d := by
  have hp : finitePrefix b (prefixDigitStream b s n d) n = finitePrefix b c n := by
    unfold finitePrefix
    apply congrArg (fun z : ℝ => (seed b : ℝ) / (denom b 0 : ℝ) + z)
    apply Finset.sum_congr rfl
    intro j hj
    rw [hd j (Finset.mem_range.mp hj)]
  have htail := value_sub_finitePrefix_bounds b hb s hs ht c hc n
  change 0 < value b c - finitePrefix b c n ∧
    value b c - finitePrefix b c n ≤ coverWidth b s n at htail
  change finitePrefix b (prefixDigitStream b s n d) n ≤ value b c ∧
    value b c ≤ finitePrefix b (prefixDigitStream b s n d) n + coverWidth b s n
  rw [hp]
  constructor
  · linarith only [htail.1]
  · linarith only [htail.2]

end NumberTheory.Frontdoor
