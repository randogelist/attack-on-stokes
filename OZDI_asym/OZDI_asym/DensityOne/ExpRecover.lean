import OZDI_asym.DensityOne.ReverseStep
import OZDI_asym.DensityOne.PolyLoss

/-!
# Quantitative uniqueness on the exponential grid

The height N k counts the available polynomial coefficients at frequency k.
A weighted Rolle step spends one sample to decrease one positive height.
Only the initial samples must be separated. Each backwards step uses one
value before differentiation, so the intermediate zeros need no gap bound.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

private theorem recover_profile {t s : ℕ} (hs : 8 ≤ s) (ht : t + 1 ≤ s)
    (n : ℕ) (N : ℕ → ℕ) (hN : ∀ k ≤ t, N k ≤ t + 1)
    (hn : ∑ k ∈ Finset.range (t + 1), N k = n)
    (a : Index → ℝ) (ha : ∀ k ≤ t, ∀ m : ℕ, N k ≤ m → a (k,m) = 0)
    (g : Polynomial ℝ) {H : ℝ} (hH : 0 ≤ H) (hd : g.natDegree ≤ s)
    (hg : ∀ m, |g.coeff m| ≤ H) (Z : Finset ℝ) (hz : n ≤ Z.card)
    (hZ : ∀ x ∈ Z, 0 ≤ x ∧ x ≤ (s:ℝ))
    (he : ∀ x ∈ Z, expGrid t a x = g.eval x) :
    ∀ k ≤ t, ∀ m ≤ t, |a (k,m)| ≤ H * (Real.exp ((s:ℝ)^5)) ^ (2*n) := by
  induction n generalizing N a g H Z with
  | zero =>
    intro k hk m _
    have h : N k ≤ ∑ j ∈ Finset.range (t + 1), N j :=
      Finset.single_le_sum (f := N) (fun j _ => Nat.zero_le _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
    rw [hn] at h
    rw [ha k hk m (h.trans (Nat.zero_le m)), abs_zero]
    positivity
  | succ n ih =>
    obtain ⟨l, hl, hpos⟩ : ∃ l ≤ t, 0 < N l := by
      by_contra h
      have hzero : ∑ k ∈ Finset.range (t + 1), N k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        by_contra hk0
        exact h ⟨k, Nat.le_of_lt_succ (Finset.mem_range.mp hk), Nat.pos_of_ne_zero hk0⟩
      omega
    let M (k : ℕ) := if k = l then N k - 1 else N k
    have hM : ∀ k ≤ t, M k ≤ t + 1 := by
      intro k hk
      have := hN k hk
      unfold M
      split <;> omega
    have hm : ∑ k ∈ Finset.range (t + 1), M k = n := by
      have h : ∑ k ∈ Finset.range (t + 1), (M k + if k = l then 1 else 0) = n + 1 := by
        refine Eq.trans (Finset.sum_congr rfl ?_) hn
        intro k _
        by_cases hkl : k = l
        · subst k
          simp only [M, if_pos rfl]
          exact Nat.sub_add_cancel (show 1 ≤ N l from hpos)
        · simp [M, hkl]
      have hl' : l < t + 1 := Nat.lt_succ_of_le hl
      simpa [Finset.sum_add_distrib, hl'] using h
    have hstep : ∀ k ≤ t, ∀ m : ℕ, M k ≤ m → expStep l a (k,m) = 0 := by
      intro k hk m hkm
      by_cases hkl : k = l
      · subst k
        simp only [M, if_pos rfl] at hkm
        simp [expStep, ha l hl (m+1) (by omega)]
      · simp only [M, if_neg hkl] at hkm
        simp [expStep, ha k hk m hkm, ha k hk (m+1) (by omega)]
    have htop : ∀ k ≤ t, a (k,t+1) = 0 := fun k hk => ha k hk _ (hN k hk)
    obtain ⟨T, hc, hT, he'⟩ := weighted_rolle t l a htop g Z hZ he
    obtain ⟨hd', hg'⟩ := poly_step_bound hs (show l ≤ s by omega) hH g hd hg
    let E := Real.exp ((s:ℝ)^5)
    have hE : 1 ≤ E := Real.one_le_exp_iff.mpr (by positivity)
    have hHE : 0 ≤ H * E := mul_nonneg hH (zero_le_one.trans hE)
    have hrec := ih M hM hm (expStep l a) hstep (polyStep l g) hHE hd' hg'
      T (by omega) hT he'
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < Z.card by omega)
    have hf : |expGrid t a x| ≤ H * E * E^(2*n) := by
      rw [he x hx]
      exact (poly_eval_bound hs hH g hd hg (hZ x hx)).trans
        (le_mul_of_one_le_right hHE (one_le_pow₀ hE))
    intro k hk m hmt
    refine (reverse_step a hs ht hl htop (mul_nonneg hHE (pow_nonneg (zero_le_one.trans hE) _)) (hZ x hx)
      hf hrec k hk m hmt).trans_eq ?_
    unfold E
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]
    ring

theorem exp_recover {t s : ℕ} (hs : 8 ≤ s) (ht : t + 1 ≤ s)
    (a : Index → ℝ) (ha : ∀ k ≤ t, ∀ m : ℕ, t + 1 ≤ m → a (k,m) = 0)
    (g : Polynomial ℝ) {H : ℝ} (hH : 0 ≤ H) (hd : g.natDegree ≤ s)
    (hg : ∀ n, |g.coeff n| ≤ H) (Z : Finset ℝ) (hz : Z.card = (t + 1)^2)
    (hZ : ∀ x ∈ Z, 0 ≤ x ∧ x ≤ (s:ℝ))
    (he : ∀ x ∈ Z, expGrid t a x = g.eval x) :
    ∀ k ≤ t, ∀ m ≤ t, |a (k,m)| ≤ H * (Real.exp ((s:ℝ)^5)) ^ (2*((t+1)^2)) :=
  recover_profile hs ht ((t+1)^2) (fun _ => t + 1) (fun _ _ => le_rfl)
    (by simp [pow_two]) a ha g hH hd hg Z hz.ge hZ he

end Secondgen.Admission.OZDIAsym.DensityOne

end
