import CollatzUniformPrefixBound.Spine.Tails

/-! Uniform smallness at each fixed carry budget. No numerical cutoff
has to be evaluated for the final power 5005. -/
noncomputable section
namespace CollatzUniformPrefixBound
set_option autoImplicit false
set_option maxHeartbeats 1600000

theorem small_geometric (k : ℕ) {q A ε : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hA : 0 ≤ A) (he : 0 < ε) :
    ∃ J : ℕ, ∀ n : ℕ, J ≤ n → A * ((n:ℝ)+1)^k * q^n ≤ ε := by
  obtain ⟨B,hB,h⟩ := geom_cost (k+1) hq hq'
  obtain ⟨J,hJ⟩ := exists_nat_gt (A*B/ε)
  refine ⟨J,fun n hn => ?_⟩
  have hh : A*B ≤ ((n:ℝ)+1)*ε :=
    (div_le_iff₀ he).mp (hJ.le.trans
      ((Nat.cast_le.mpr hn).trans (le_add_of_nonneg_right zero_le_one)))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)+1)
  calc
    _ = A * (((n:ℝ)+1)^(k+1)*q^n) := by rw [pow_succ]; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (h n) hA).trans hh

theorem small_binary (k : ℕ) {A ε : ℝ} (hA : 0 ≤ A) (he : 0 < ε) :
    ∃ J : ℕ, ∀ r : ℕ, 2^J ≤ r → A * ((Nat.log 2 r:ℝ)+1)^k ≤ ε * r := by
  obtain ⟨J,hJ⟩ := small_geometric k (by norm_num : (0:ℝ)<1/2) (by norm_num) hA he
  refine ⟨J,fun r hr => ?_⟩
  let m := Nat.log 2 r
  have hm : J ≤ m := Nat.le_log_of_pow_le (by decide : 1 < 2) hr
  have hp : (2:ℝ)^m ≤ (r:ℝ) := by
    have hr' : r ≠ 0 := (lt_of_lt_of_le (by positivity) hr).ne'
    exact_mod_cast Nat.pow_log_le_self 2 hr'
  have hb := hJ m hm
  rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left hp he.le)

def cost (K r : ℕ) : ℝ :=
  let L := r/(100*(K+1))
  let g := Nat.log 2 r + 1
  ((K+1:ℕ):ℝ) * (((r:ℝ)+1)*(3/2)*(121/128:ℝ)^L +
    (13*(g:ℝ)+1)^K / Real.sqrt ((L:ℝ)+1))

theorem cost_small (K : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
      1000 ≤ r ∧ 100*(Nat.log 2 r+1) ≤ r ∧ 1 ≤ r/(100*(K+1)) ∧ cost K r ≤ δ := by
  let d := 100*(K+1)
  have dp : 0 < d := by unfold d; positivity
  let ε := δ / (2 * ((K+1:ℕ):ℝ))
  have ep : 0 < ε := by unfold ε; positivity
  obtain ⟨J,hJ⟩ := small_binary 1 (by norm_num : (0:ℝ) ≤ 100) (by norm_num : (0:ℝ) < 1)
  obtain ⟨H,hH⟩ := small_binary (2*K)
    (by positivity : 0 ≤ (d:ℝ)*14^(2*K)) (by positivity : 0 < ε^2)
  obtain ⟨T,hT⟩ := small_geometric 1 (by norm_num : (0:ℝ) < 121/128)
    (by norm_num) (by positivity : 0 ≤ (d:ℝ)*(3/2)) ep
  -- Keep the four natural cutoffs separate. No linear arithmetic on
  -- a cast of a power or a product of variables is needed.
  refine ⟨max (max 1000 (2^J)) (max (2^H) ((T+1)*d)), fun r hr => ?_⟩
  obtain ⟨hr₁, hr₂⟩ := max_le_iff.mp hr
  obtain ⟨h1000, hj⟩ := max_le_iff.mp hr₁
  obtain ⟨hh, htprod⟩ := max_le_iff.mp hr₂
  let L := r/d
  let g := Nat.log 2 r + 1
  have ht : T+1 ≤ L := (Nat.le_div_iff_mul_le dp).mpr htprod
  have hl : (r:ℝ)+1 ≤ (d:ℝ)*((L:ℝ)+1) := by
    have hb : r < (L+1)*d := (Nat.div_lt_iff_lt_mul dp).mp (by change L < L+1; omega)
    rw [mul_comm]
    exact_mod_cast (show r+1 ≤ (L+1)*d by omega)
  have hg := hJ r hj
  rw [pow_one, one_mul] at hg
  refine ⟨h1000, by exact_mod_cast hg, show 1 ≤ L from le_trans (Nat.succ_pos T) ht, ?_⟩
  have ha : ((r:ℝ)+1)*(3/2)*(121/128:ℝ)^L ≤ ε := by
    have h := hT L ((Nat.le_succ T).trans ht)
    rw [pow_one] at h
    refine le_trans ?_ h
    rw [mul_right_comm (d:ℝ) (3/2)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl (by norm_num)) (by positivity)
  have hb : (13*(g:ℝ)+1)^K / Real.sqrt ((L:ℝ)+1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have hg' : 13*(g:ℝ)+1 ≤ 14*((Nat.log 2 r:ℝ)+1) := by
      unfold g
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 r)]
    have hs : ((13*(g:ℝ)+1)^K)^2 ≤ (ε * Real.sqrt ((L:ℝ)+1))^2 := by
      rw [← pow_mul, mul_comm K 2, mul_pow ε, Real.sq_sqrt (by positivity)]
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr dp : (0:ℝ) < d)
      calc
        _ ≤ (d:ℝ) * (14*((Nat.log 2 r:ℝ)+1))^(2*K) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hg' _) (by positivity)
        _ ≤ ε^2*r := by rw [mul_pow,← mul_assoc]; exact hH r hh
        _ ≤ _ := by
          rw [mul_left_comm (d:ℝ)]
          exact mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)
    exact le_of_sq_le_sq hs (by positivity)
  change ((K+1:ℕ):ℝ) * (((r:ℝ)+1)*(3/2)*(121/128:ℝ)^L +
    (13*(g:ℝ)+1)^K / Real.sqrt ((L:ℝ)+1)) ≤ δ
  refine (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity :
    0 ≤ ((K+1:ℕ):ℝ))).trans_eq ?_
  unfold ε
  field_simp
  <;> ring

end CollatzUniformPrefixBound
end
