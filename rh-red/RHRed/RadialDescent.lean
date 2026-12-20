import RHRed.RadialShell

/-!
# An integer deficit for fourth-power sampling

The signed prime error and its interpolation are those of RHCriterion and
RHRed.RadialShell. This module isolates three precise hypotheses. Calibration
compares the integer product to an annular increment. Terminal bounds a
subsequence at infinity. Growth is the proposed arithmetic estimate.
-/
set_option autoImplicit false

namespace RHRed.RadialDescent

open Filter

noncomputable def err (d : Nat.Primes) (x : ℝ) :=
  primeError d.1 18480 x

noncomputable def rate (ε : ℝ) := 8 * ε + (2 : ℝ)⁻¹ - 1
noncomputable def cutoff (n : ℕ) := (n : ℝ) ^ 4
noncomputable def allowance (ε : ℝ) (n : ℕ) := cutoff n ^ rate ε / 32

def Sampled : Prop :=
  ∀ d : Nat.Primes, (d.1 : ZMod 18480) = 9239 →
    ∀ ε : ℝ, 0 < ε / 6 ∧ ε < 1 / 100 →
      ∀ᶠ n : ℕ in atTop, err d (cutoff n) ≤ allowance ε n

/-- Only the difference of the errors is tested. The additive constant cancels. -/
def Annuli : Prop :=
  ∀ d : Nat.Primes, (d.1 : ZMod 18480) = 9239 →
    ∀ ε : ℝ, 0 < ε / 6 ∧ ε < 1 / 100 →
      ∀ᶠ n : ℕ in atTop, err d (cutoff n) - err d (cutoff (2*n)) ≤
        allowance ε n - allowance ε (2*n)

/-- A terminal condition, independently of any RH-strength error estimate. -/
def Terminal : Prop :=
  ∀ d : Nat.Primes, (d.1 : ZMod 18480) = 9239 →
    ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
      ∃ j : ℕ, err d (cutoff (2^j * n)) ≤ δ

theorem sampled_of_annuli (h : Annuli) (ht : Terminal) : Sampled := by
  intro d hd ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h d hd ε hε)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  obtain ⟨hnN, hn1⟩ := max_le_iff.mp hn
  let f (k : ℕ) := err d (cutoff k) - allowance ε k
  have grow (k : ℕ) (hk : N ≤ k) : f k ≤ f (2*k) := by
    unfold f
    linarith only [hN k hk]
  have chain (j : ℕ) : f n ≤ f (2^j * n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', mul_assoc]
      exact ih.trans (grow _ (hnN.trans (Nat.le_mul_of_pos_left n (by positivity : 0 < (2:ℕ)^j))))
  by_contra! hbad
  have hp : 0 < f n := sub_pos.mpr hbad
  obtain ⟨j, hj⟩ := ht d hd n hn1 (f n / 2) (by positivity)
  have he : f (2^j * n) ≤ err d (cutoff (2^j * n)) := by
    unfold f
    apply sub_le_self
    unfold allowance cutoff
    positivity
  linarith only [hp, chain j, he, hj]

/-- Use the left endpoint as the witness in each fourth-power shell.
The exponent conversion includes the square root in the shell criterion. -/
theorem shell_of_sampled (H : Sampled) : RHRed.RadialShell.ShellBound := by
  intro d hd δ hδ
  let ε := min (1/200 : ℝ) (δ/32)
  have he : 0 < ε := lt_min (by norm_num) (div_pos hδ (by norm_num))
  have hsmall : ε ≤ 1/200 := min_le_left _ _
  have hδ' : ε ≤ δ/32 := min_le_right _ _
  have hε : 0 < ε/6 ∧ ε < 1/100 := ⟨div_pos he (by norm_num), by linarith only [hsmall]⟩
  filter_upwards [H d hd ε hε, eventually_ge_atTop (1:ℕ)] with j hj hj1
  have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj1
  have hj0 : 0 < (j:ℝ) := zero_lt_one.trans_le h1
  refine ⟨(j:ℝ)^4, le_rfl, pow_le_pow_left₀ hj0.le (by linarith) 4, ?_⟩
  have hp : 0 < (j:ℝ)^4 := by positivity
  have hu : primeError d.1 18480 ((j:ℝ)^4) ≤ ((j:ℝ)^4) ^ rate ε :=
    hj.trans (div_le_self (Real.rpow_nonneg hp.le _) (by norm_num : (1:ℝ) ≤ 32))
  refine (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)).trans ?_
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add hp, ← Real.rpow_natCast, ← Real.rpow_mul hj0.le]
  apply Real.rpow_le_rpow_of_exponent_le h1
  unfold rate
  push_cast
  linarith only [hδ']

theorem fixed_of_sampled (H : Sampled) : RHInterchange.FixedPrimeBound :=
  RHRed.RadialShell.fixed_of_shell (shell_of_sampled H)

theorem fromAnnuli (h : Annuli) (ht : Terminal) : _root_.RiemannHypothesis :=
  RHInterchange.fromFixedBound (fixed_of_sampled (sampled_of_annuli h ht))

/-- Keep the primality, congruence and bounded nonsquare tests executable.
The last test checks exactly the representatives in [0,d). -/
def primeSet (d n : ℕ) : Finset ℕ :=
  @Finset.filter ℕ
    (fun p => p.Prime ∧ p % 18480 = 1 ∧ ∀ z ∈ Finset.range d, z^2 % d ≠ p % d)
    (fun p => @instDecidableAnd _ _ (Nat.decidablePrime p)
      (@instDecidableAnd _ _ (Nat.decEq (p % 18480) 1)
        (@Finset.decidableDforallFinset ℕ (Finset.range d)
          (fun z _ => z^2 % d ≠ p % d)
          (fun z _ => @instDecidableNot _ (Nat.decEq (z^2 % d) (p % d))))))
    (Finset.Icc 2 (16*n^4))

theorem mem_primeSet {p d n : ℕ} : p ∈ primeSet d n ↔
    p ∈ Finset.Icc 2 (16*n^4) ∧ p.Prime ∧ p % 18480 = 1 ∧
      ∀ z ∈ Finset.range d, z^2 % d ≠ p % d := by
  rw [primeSet, Finset.mem_filter]

def multiplicity (n p : ℕ) : ℕ := min (15*n^2) (16*n^6 / p - n^2)

def bits (d n : ℕ) : ℕ :=
  Nat.log 2 (∏ p ∈ primeSet d n, p ^ multiplicity n p)

/-- Natural subtraction keeps only a shortfall. -/
def deficit (d n : ℕ) : ℕ := n^6 - 120 * bits d n

/-- This is the unproved arithmetic estimate. The right side is n^(4+32ε). -/
def Growth : Prop :=
  ∀ d : Nat.Primes, (d.1 : ZMod 18480) = 9239 →
    ∀ ε : ℝ, 0 < ε / 6 ∧ ε < 1 / 100 →
      ∀ᶠ n : ℕ in atTop, (deficit d.1 n : ℝ) ≤ (n : ℝ)^6 * cutoff n ^ rate ε

/-- The companion derivation gives the stronger constant 960/log 2.
This finite comparison still needs formalization. -/
def Calibration : Prop :=
  ∀ d : Nat.Primes, (d.1 : ZMod 18480) = 9239 → ∀ n : ℕ, 1 ≤ n →
    64 * (n : ℝ)^6 * (err d (cutoff n) - err d (cutoff (2*n))) ≤
      (deficit d.1 n : ℝ)

private theorem shrink {ε : ℝ} (hε : ε < 1 / 100) (n : ℕ) :
    cutoff (2*n) ^ rate ε ≤ cutoff n ^ rate ε / 2 := by
  have hp : rate ε ≤ -(1/4 : ℝ) := by unfold rate; linarith
  have h16 : (16 : ℝ) ^ rate ε ≤ 1 / 2 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 16) hp).trans_eq ?_
    rw [show (16 : ℝ) = 2^(4 : ℕ) by norm_num,
      ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [show ((4 : ℕ) : ℝ) * (-(1/4 : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have heq : cutoff (2*n) = 16 * cutoff n := by
    unfold cutoff
    push_cast
    ring
  have h0 : 0 ≤ cutoff n := by unfold cutoff; positivity
  rw [heq, Real.mul_rpow (by norm_num) h0]
  exact (mul_le_mul_of_nonneg_right h16 (Real.rpow_nonneg h0 _)).trans_eq (by ring)

theorem annuli_of_growth (hc : Calibration) (h : Growth) : Annuli := by
  intro d hd ε hε
  filter_upwards [h d hd ε hε, eventually_ge_atTop (1 : ℕ)] with n hn hn1
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he := (hc d hd n hn1).trans hn
  have hscaled : 64 * (err d (cutoff n) - err d (cutoff (2*n))) ≤
      cutoff n ^ rate ε := by
    apply le_of_mul_le_mul_left _ (pow_pos hpos 6)
    rw [← mul_assoc, mul_comm ((n : ℝ)^6) 64]
    exact he
  unfold allowance
  linarith only [hscaled, shrink hε.2 n]

theorem fromDeficit (hc : Calibration) (ht : Terminal) (h : Growth) :
    _root_.RiemannHypothesis :=
  fromAnnuli (annuli_of_growth hc h) ht

end RHRed.RadialDescent

#check RHRed.RadialDescent.fromDeficit
#print axioms RHRed.RadialDescent.sampled_of_annuli
#print axioms RHRed.RadialDescent.shell_of_sampled
#print axioms RHRed.RadialDescent.annuli_of_growth
#print axioms RHRed.RadialDescent.fromAnnuli
#print axioms RHRed.RadialDescent.fromDeficit
