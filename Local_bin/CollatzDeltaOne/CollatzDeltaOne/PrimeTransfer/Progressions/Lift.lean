import CollatzDeltaOne.PrimeTransfer.Progressions.Reach

/-! Lift ternary digits while holding the residue modulo q fixed. -/
namespace CollatzDeltaOne.PrimeTransfer.Progressions
open CollatzAP CollatzDensity
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {q s r : ℕ}

lemma choose_stride (hq : 0 < q) :
    ∃ s r : ℕ, r % 3 = 1 ∧ q.totient ∣ 3^s*r := by
  obtain ⟨s,w,hw,he⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd (Nat.totient_pos.mpr hq).ne' 3 (by decide)
  rw [Nat.dvd_iff_mod_eq_zero] at hw
  by_cases h : w%3 = 1
  · exact ⟨s,w,h,by rw [he]⟩
  · exact ⟨s,w*2,by omega,by rw [he,← mul_assoc]; exact dvd_mul_right _ _⟩

lemma fixed (h2 : Nat.Coprime 2 q) (h3 : Nat.Coprime 3 q)
    {j : ℕ} (hj : q.totient ∣ j) (n : ℕ) : pivot j n ≡ n [MOD q] := by
  obtain ⟨k,rfl⟩ := hj
  have hc : Nat.Coprime 4 q := h2.pow_left 2
  have hh := (Nat.ModEq.pow_totient hc).pow k
  rw [← pow_mul,one_pow] at hh
  have hm := hh.mul_right (3*n+1)
  rw [← pivot_center,one_mul] at hm
  exact Nat.ModEq.cancel_left_of_coprime h3.symm.gcd_eq_one
    (Nat.ModEq.add_right_cancel' 1 hm)

lemma jump_iter (k n m : ℕ) :
    pivot (3^k*m) n ≡ n + 3^k*m [MOD 3*3^k] := by
  induction m with
  | zero => simp [pivot,Nat.ModEq]
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm (3^k*m), pivot_add, Nat.add_comm (3^k),
      ← Nat.add_assoc]
    exact (show pivot (3^k) (pivot (3^k*m) n) ≡ pivot (3^k*m) n + 3^k
      [MOD 3*3^k] from pivot_ternary_jump k _).trans (ih.add_right _)

lemma jump (hr : r%3 = 1) (k n : ℕ) :
    pivot (3^k*r) n ≡ n+3^k [MOD 3*3^k] := by
  apply (jump_iter k n r).trans
  have hm : r ≡ 1 [MOD 3] := hr
  have he := hm.mul_left' (3^k)
  rw [mul_one,mul_comm (3^k) 3] at he
  exact he.add_left _

theorem lift_residue (h2 : Nat.Coprime 2 q) (h3 : Nat.Coprime 3 q)
    (hr : r%3=1) (hd : q.totient ∣ 3^s*r) (n c : ℕ) (hn : n ≡ c [MOD 3^s])
    (h : ℕ) (hs : s ≤ h) :
    ∃ j ≤ 3^h*r, pivot j n ≡ c [MOD 3^h] ∧ pivot j n ≡ n [MOD q] := by
  induction h,hs using Nat.le_induction with
  | base => exact ⟨0,Nat.zero_le _,hn,Nat.ModEq.refl _⟩
  | succ k hk ih =>
    obtain ⟨j,hj,hc,hq⟩ := ih
    let d := 3^k*r
    have hl : j ≤ d := hj
    have he (y : ℕ) : pivot d y ≡ y [MOD q] :=
      fixed h2 h3 (hd.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hk) r)) _
    have ht (y : ℕ) : pivot d y ≡ y+3^k [MOD 3*3^k] := jump hr k y
    rw [pow_succ', mul_assoc]
    rcases ternary_residue_cover _ c (pivot j n) (by positivity) hc with ha|ha|ha
    · exact ⟨j,by omega,ha,hq⟩
    · refine ⟨d+j,by change d+j ≤ 3*d; omega,?_⟩
      rw [pivot_add]
      exact ⟨(ht _).trans ha,(he _).trans hq⟩
    · refine ⟨d+(d+j),by change d+(d+j) ≤ 3*d; omega,?_⟩
      rw [pivot_add,pivot_add]
      have he' := (ht (pivot d (pivot j n))).trans ((ht (pivot j n)).add_right (3^k))
      rw [show pivot j n + 3^k + 3^k = pivot j n + 2*3^k by omega] at he'
      exact ⟨he'.trans ha,(he _).trans ((he _).trans hq)⟩

#print axioms lift_residue
end CollatzDeltaOne.PrimeTransfer.Progressions
