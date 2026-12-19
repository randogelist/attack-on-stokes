import OZDI_asym.DensityOne.WeightedRolle

/-!
# Recover a coefficient grid after one weighted derivative

Off the selected frequency, recover coefficients from high to low degree.
At the selected frequency, differentiation loses only the constant term.
One sampled value recovers this last coefficient.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

private theorem reverse_gap {l k : ℕ} (h : k ≠ l) :
    1 ≤ |2 * (l : ℝ) - 2 * (k : ℝ)| := by
  rcases lt_or_gt_of_ne h with h | h
  · have h' : (k : ℝ) + 1 ≤ l := by exact_mod_cast (show k + 1 ≤ l from h)
    linarith [le_abs_self (2 * (l : ℝ) - 2 * (k : ℝ))]
  · have h' : (l : ℝ) + 1 ≤ k := by exact_mod_cast (show l + 1 ≤ k from h)
    linarith [neg_le_abs (2 * (l : ℝ) - 2 * (k : ℝ))]

private theorem reverse_off_frequency {t l k : ℕ} (a : Index → ℝ) {B s : ℝ}
    (ht : ((t + 1 : ℕ) : ℝ) ≤ s) (hB : 0 ≤ B) (hkl : k ≠ l)
    (ha : a (k,t+1) = 0) (hd : ∀ m ≤ t, |expStep l a (k,m)| ≤ B) :
    ∀ m ≤ t, |a (k,m)| ≤ B * Real.exp (s ^ 2) := by
  have hs : 0 ≤ s := (Nat.cast_nonneg _).trans ht
  have hrec : ∀ n m : ℕ, m + n = t + 1 →
      |a (k,m)| ≤ B * Real.exp ((n : ℝ) * s) := by
    intro n
    induction n with
    | zero =>
      intro m hm
      rw [show m = t + 1 by omega, ha, abs_zero]
      positivity
    | succ n ih =>
      intro m hm
      have hm' : m ≤ t := by omega
      have hm1 : (m : ℝ) + 1 ≤ s := by
        exact le_trans (by exact_mod_cast Nat.succ_le_succ hm') ht
      have hnext := ih (m+1) (by omega)
      have h₀ : B ≤ B * Real.exp ((n : ℝ) * s) :=
        le_mul_of_one_le_right hB (Real.one_le_exp_iff.mpr (by positivity))
      calc
        |a (k,m)| ≤ |(2 * (l : ℝ) - 2 * (k : ℝ)) * a (k,m)| := by
          rw [abs_mul]
          exact le_mul_of_one_le_left (abs_nonneg _) (reverse_gap hkl)
        _ = |expStep l a (k,m) - ((m : ℝ) + 1) * a (k,m+1)| := by simp [expStep]
        _ ≤ |expStep l a (k,m)| + |((m : ℝ) + 1) * a (k,m+1)| := abs_sub _ _
        _ ≤ B + s * (B * Real.exp ((n : ℝ) * s)) := by
          rw [abs_mul, abs_of_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity)]
          exact add_le_add (hd m hm') (mul_le_mul hm1 hnext (abs_nonneg _) hs)
        _ ≤ B * Real.exp ((n : ℝ) * s) + s * (B * Real.exp ((n : ℝ) * s)) :=
          add_le_add h₀ le_rfl
        _ = (s + 1) * (B * Real.exp ((n : ℝ) * s)) := by ring
        _ ≤ Real.exp s * (B * Real.exp ((n : ℝ) * s)) :=
          mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)
        _ = B * Real.exp ((n.succ : ℝ) * s) := by
          rw [Nat.cast_succ, add_mul, one_mul, Real.exp_add]
          ring
  intro m hm
  refine (hrec (t+1-m) m (by omega)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_monotone ?_) hB)
  rw [sq]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Nat.sub_le _ _)).trans ht) hs

private theorem reverse_other_terms {t l : ℕ} (a : Index → ℝ) {B s : ℝ}
    (ht : ((t + 1 : ℕ) : ℝ) ≤ s) (hB : 0 ≤ B) (ha : ∀ k ≤ t, a (k,t+1) = 0)
    (hd : ∀ k ≤ t, ∀ m ≤ t, |expStep l a (k,m)| ≤ B) :
    ∀ k ≤ t, ∀ m ≤ t, (k,m) ≠ (l,0) → |a (k,m)| ≤ B * Real.exp (s ^ 2) := by
  intro k hk m hm hne
  by_cases hkl : k = l
  · subst k
    cases m with
    | zero => exact (hne rfl).elim
    | succ m =>
      have he : |((m : ℝ) + 1) * a (l,m+1)| ≤ B := by
        simpa [expStep] using hd l hk m (by omega)
      rw [abs_mul, abs_of_nonneg (show 0 ≤ (m : ℝ) + 1 by positivity)] at he
      exact (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ (m : ℝ) + 1 by
        linarith [Nat.cast_nonneg (α := ℝ) m])).trans
        (he.trans (le_mul_of_one_le_right hB (Real.one_le_exp_iff.mpr (sq_nonneg _))))
  · exact reverse_off_frequency a ht hB hkl (ha k hk) (hd k hk) m hm

private theorem reverse_constant {t l : ℕ} (a : Index → ℝ) {B s x : ℝ}
    (ht : ((t + 1 : ℕ) : ℝ) ≤ s) (hl : l ≤ t) (hB : 0 ≤ B)
    (hx : 0 ≤ x ∧ x ≤ s) (hf : |expGrid t a x| ≤ B)
    (ha : ∀ k ≤ t, ∀ m ≤ t, (k,m) ≠ (l,0) → |a (k,m)| ≤ B * Real.exp (s ^ 2)) :
    |a (l,0)| ≤ B * Real.exp (5 * s ^ 2) := by
  have hs : 0 ≤ s := hx.1.trans hx.2
  have hts (k : ℕ) (hk : k ≤ t) : (k : ℝ) ≤ s :=
    (Nat.cast_le.mpr (hk.trans (Nat.le_succ t))).trans ht
  let f : Index → ℝ := fun i =>
    a i * x ^ i.2 * Real.exp (-(2 * (i.1 : ℝ)) * x)
  let S := (grid t).erase (l,0)
  have hlmem : (l,0) ∈ grid t :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl),
      Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have he : expGrid t a x = (∑ i ∈ S, f i) + f (l,0) := by
    unfold S
    rw [Finset.sum_erase_add _ _ hlmem]
    simp only [grid, Finset.sum_product, expGrid, f]
  have hcard : (S.card : ℝ) ≤ s ^ 2 := by
    have hc : S.card ≤ (grid t).card := Finset.card_le_card (Finset.erase_subset _ _)
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [grid, Finset.card_product, Finset.card_range, Nat.cast_mul, sq]
    exact mul_self_le_mul_self (Nat.cast_nonneg _) ht
  have hterm : ∀ i ∈ S, |f i| ≤ B * Real.exp (2 * s ^ 2) := by
    rintro ⟨k,m⟩ hi
    obtain ⟨hne, hkm⟩ := Finset.mem_erase.mp hi
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
    have hk' : k ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hm' : m ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    have hxexp : x ≤ Real.exp s := hx.2.trans (by linarith [Real.add_one_le_exp s])
    have hpow : x ^ m ≤ Real.exp (s ^ 2) := by
      refine (pow_le_pow_left₀ hx.1 hxexp m).trans ?_
      rw [← Real.exp_nat_mul, sq]
      exact Real.exp_monotone (mul_le_mul_of_nonneg_right (hts m hm') hs)
    have hdecay : Real.exp (-(2 * (k : ℝ)) * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) hx.1)
    change |a (k,m) * x ^ m * Real.exp (-(2 * (k : ℝ)) * x)| ≤ _
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine (mul_le_of_le_one_right (abs_nonneg _) hdecay).trans ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hx.1 _), two_mul, Real.exp_add, ← mul_assoc]
    exact mul_le_mul (ha k hk' m hm' hne) hpow (pow_nonneg hx.1 _) (by positivity)
  have hsum : |∑ i ∈ S, f i| ≤ s ^ 2 * (B * Real.exp (2 * s ^ 2)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard (by positivity)
  have hmain : |f (l,0)| ≤ B * Real.exp (3 * s ^ 2) := by
    calc
      _ = |expGrid t a x - (∑ i ∈ S, f i)| := by rw [he, add_sub_cancel_left]
      _ ≤ |expGrid t a x| + |∑ i ∈ S, f i| := abs_sub _ _
      _ ≤ B + s ^ 2 * (B * Real.exp (2 * s ^ 2)) := add_le_add hf hsum
      _ ≤ B * Real.exp (2 * s ^ 2) + s ^ 2 * (B * Real.exp (2 * s ^ 2)) :=
        add_le_add (le_mul_of_one_le_right hB (Real.one_le_exp_iff.mpr (by positivity))) le_rfl
      _ = (s ^ 2 + 1) * (B * Real.exp (2 * s ^ 2)) := by ring
      _ ≤ Real.exp (s ^ 2) * (B * Real.exp (2 * s ^ 2)) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)
      _ = B * Real.exp (3 * s ^ 2) := by
        rw [show 3 * s ^ 2 = s ^ 2 + 2 * s ^ 2 by ring, Real.exp_add]
        ring
  have hprod : |a (l,0)| * Real.exp (-(2 * (l : ℝ)) * x) ≤ B * Real.exp (3 * s ^ 2) := by
    simpa only [f, pow_zero, mul_one, abs_mul, abs_of_pos (Real.exp_pos _)] using hmain
  have hex : 2 * (l : ℝ) * x ≤ 2 * s ^ 2 := by
    rw [mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hts l hl) hx.2 hx.1 hs) (by norm_num)
  calc
    |a (l,0)| = |a (l,0)| * Real.exp (-(2 * (l : ℝ)) * x) *
        Real.exp (2 * (l : ℝ) * x) := by
      rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ B * Real.exp (3 * s ^ 2) * Real.exp (2 * s ^ 2) :=
      mul_le_mul hprod (Real.exp_monotone hex) (Real.exp_pos _).le (by positivity)
    _ = B * Real.exp (5 * s ^ 2) := by
      rw [mul_assoc, ← Real.exp_add, show 3 * s ^ 2 + 2 * s ^ 2 = 5 * s ^ 2 by ring]

/-- Recover all old coefficients from one old value and the new coefficients. -/
theorem reverse_step {t l s : ℕ} (a : Index → ℝ) {B x : ℝ}
    (hs : 8 ≤ s) (ht : t+1 ≤ s) (hl : l ≤ t) (ha : ∀ k ≤ t, a (k,t+1) = 0)
    (hB : 0 ≤ B) (hx : 0 ≤ x ∧ x ≤ (s : ℝ)) (hf : |expGrid t a x| ≤ B)
    (hd : ∀ k ≤ t, ∀ m ≤ t, |expStep l a (k,m)| ≤ B) :
    ∀ k ≤ t, ∀ m ≤ t, |a (k,m)| ≤ B * Real.exp ((s : ℝ) ^ 5) := by
  have hs' : 8 ≤ (s : ℝ) := by exact_mod_cast hs
  have ht' : ((t+1 : ℕ) : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr ht
  have hp : 5 * (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 5 := by
    have h3 : 5 ≤ (s : ℝ) ^ 3 := by
      have h := pow_le_pow_right₀ (show 1 ≤ (s : ℝ) by linarith) (by decide : 1 ≤ 3)
      rw [pow_one] at h
      linarith
    exact (mul_le_mul_of_nonneg_right h3 (sq_nonneg (s : ℝ))).trans_eq (by ring)
  have hrest := reverse_other_terms a ht' hB ha hd
  intro k hk m hm
  by_cases he : (k,m) = (l,0)
  · rw [he]
    exact (reverse_constant a ht' hl hB hx hf hrest).trans
      (mul_le_mul_of_nonneg_left (Real.exp_monotone hp) hB)
  · have hp' : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 5 := by linarith [sq_nonneg (s : ℝ)]
    exact (hrest k hk m hm he).trans (mul_le_mul_of_nonneg_left (Real.exp_monotone hp') hB)

end Secondgen.Admission.OZDIAsym.DensityOne

end
