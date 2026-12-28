import CollatzNaturalClock.main

namespace CollatzNaturalClock.BX106a

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- Additive form of the adjacent binomial ratio. It also holds at the
    edge of the support and avoids subtraction in natural numbers. -/
theorem adjacent_identity (n k : ℕ) :
    (k+1) * n.choose (k+1) + k * n.choose k = n * n.choose k := by
  induction n generalizing k with
  | zero => cases k <;> rfl
  | succ n ih =>
    cases k with
    | zero =>
      have h := ih 0
      rw [Nat.choose_succ_succ n 0]
      simp only [Nat.choose_zero_right] at h ⊢
      linarith only [h]
    | succ k =>
      rw [Nat.choose_succ_succ n (k+1), Nat.choose_succ_succ n k]
      linarith only [ih k, ih (k+1)]

/-- A lower companion to CollatzNaturalClock.central_square_le. -/
theorem center_lower (n : ℕ) (hn : 1 ≤ n) :
    ((4:ℕ)^n)^2 ≤ 4*n*(Nat.centralBinom n)^2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (n+1)^2 by positivity)
    calc
      _ = ((n+1)^2*16)*(4^n)^2 := by rw [pow_succ (4:ℕ) n]; ring
      _ ≤ ((n+1)^2*16)*(4*n*(Nat.centralBinom n)^2) := Nat.mul_le_mul_left _ ih
      _ ≤ ((n+1)^2*16)*(4*n*(Nat.centralBinom n)^2) +
          16*(n+1)*(Nat.centralBinom n)^2 := Nat.le_add_right _ _
      _ = 4*(n+1)*(2*(2*n+1)*Nat.centralBinom n)^2 := by ring
      _ = 4*(n+1)*((n+1)*Nat.centralBinom (n+1))^2 := by
        rw [Nat.succ_mul_centralBinom_succ] <;> ring
      _ = _ := by ring

private def offsetChoose (n j : ℕ) : ℕ := (2*n).choose (n+j)

private theorem adjacent_bin (n j : ℕ) :
    n * offsetChoose n j =
      n * offsetChoose n (j+1) + j * offsetChoose n j + (j+1) * offsetChoose n (j+1) := by
  unfold offsetChoose
  rw [← Nat.add_assoc n j 1]
  linarith only [adjacent_identity (2*n) (n+j)]

/-- Telescope a whole block with one fixed upper bound on the loss
    at each step. -/
private theorem block_loss {n a : ℕ} (hn : 0 < n) (j l : ℕ) (hl : j+l ≤ a) :
    offsetChoose n (j+l) ≤ offsetChoose n j ∧
    n * offsetChoose n j ≤ n * offsetChoose n (j+l) + 2*a*l * offsetChoose n j := by
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨hb, hs⟩ := ih (by omega)
    rw [← Nat.add_assoc j l 1]
    have he := adjacent_bin n (j+l)
    have h₁ : offsetChoose n (j+l+1) ≤ offsetChoose n (j+l) := by
      refine Nat.le_of_mul_le_mul_left ?_ hn
      rw [he]
      exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    have h₂ := Nat.mul_le_mul (show j+l ≤ a by omega) hb
    have h₃ := Nat.mul_le_mul (show j+l+1 ≤ a by omega) (h₁.trans hb)
    refine ⟨h₁.trans hb, ?_⟩
    linarith only [he, hs, h₂, h₃]

private theorem half_block {n a b : ℕ} (hn : 0 < n) (hb : 4*a*b ≤ n)
    (j l : ℕ) (hl : j+l ≤ a) (hsmall : l ≤ b) :
    offsetChoose n j ≤ 2 * offsetChoose n (j+l) := by
  have h := (block_loss hn j l hl).2
  have h' := Nat.mul_le_mul_right (offsetChoose n j)
    ((Nat.mul_le_mul_left (4*a) hsmall).trans hb)
  refine Nat.le_of_mul_le_mul_left ?_ hn
  linarith only [h, h']

private theorem cover_blocks {n a b : ℕ} (hn : 0 < n) (hb : 4*a*b ≤ n)
    (r i : ℕ) (hi : i ≤ a) (hcap : i ≤ r*b) :
    offsetChoose n 0 ≤ 2^r * offsetChoose n i := by
  induction r generalizing i with
  | zero =>
    rw [zero_mul] at hcap
    simp [show i = 0 by omega]
  | succ r ih =>
    rw [Nat.succ_mul] at hcap
    have h := ih (i-b) (by omega) (by omega)
    have he : i-b+(i-(i-b)) = i := by omega
    have h' := half_block hn hb (i-b) (i-(i-b)) (by omega) (by omega)
    rw [he] at h'
    calc
      _ ≤ 2^r * offsetChoose n (i-b) := h
      _ ≤ 2^r * (2 * offsetChoose n i) := Nat.mul_le_mul_left _ h'
      _ = _ := by rw [pow_succ (2:ℕ) r, mul_assoc]

/-- At most 128 blocks lose a factor of two each out to four square roots.
    The estimate is one-sided and uniform throughout this window. -/
theorem center_to_bulk {n a : ℕ} (hn : 10^6 ≤ n) (ha : a^2 ≤ 16*n) :
    Nat.centralBinom n ≤ 2^128 * (2*n).choose (n+a) := by
  have hsmall : 8*a ≤ n := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    have h := Nat.mul_le_mul_right n hn
    linarith only [ha, h, Nat.zero_le n]
  let b := a/128 + 1
  have hb : 4*a*b ≤ n := by
    have h := Nat.mul_le_mul_left a (show 128*b ≤ a+128 by unfold b; omega)
    linarith only [h, ha, hsmall]
  have hcap : a ≤ 128*b := by unfold b; omega
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact cover_blocks (by omega : 0 < n) hb 128 a le_rfl hcap

/-- A uniform integer lower bound for the mass factor in NC16.
    The extra hypothesis keeps a+1 at least a sixteenth of the square root. -/
theorem bulk {n a : ℕ} (hn : 10^6 ≤ n) (ha : a^2 ≤ 16*n)
    (hlo : n ≤ 256*(a+1)^2) :
    4^n ≤ 2^256 * (a+1) * ((2*n).choose (n+a)) := by
  have hcenter : 4^n ≤ 32*(a+1)*Nat.centralBinom n := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    calc
      _ ≤ 4*n*(Nat.centralBinom n)^2 := center_lower n (by omega)
      _ ≤ 4*(256*(a+1)^2)*(Nat.centralBinom n)^2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlo)
      _ = _ := by ring
  calc
    _ ≤ 32*(a+1)*Nat.centralBinom n := hcenter
    _ ≤ 32*(a+1)*(2^128 * (2*n).choose (n+a)) :=
      Nat.mul_le_mul_left _ (center_to_bulk hn ha)
    _ = (32*2^128)*(a+1)*((2*n).choose (n+a)) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by decide : (32:ℕ)*2^128 ≤ 2^256))

/-- Feed the additive reflection identity into the shifted binomial estimate.
    This proof only needs the first of the two consecutive differences. -/
theorem reflected_bulk {n a m : ℕ} (hn : 10^6 ≤ n) (ha : a^2 ≤ 16*n)
    (hlo : n ≤ 256*(a+1)^2)
    (hm : m + (2*n).choose (n+a+2) = (2*n).choose (n+a)) :
    4^n ≤ 2^257*n*m := by
  have hn' : 0 < n := by omega
  have h₀ := (block_loss (a := a+1) hn' a 1 le_rfl).1
  have h₁ := (block_loss (a := a+1+1) hn' (a+1) 1 le_rfl).1
  rw [show n+a+2 = n+(a+1+1) by omega] at hm
  change m + offsetChoose n (a+1+1) = offsetChoose n a at hm
  have hf : (a+1)*offsetChoose n a ≤ 2*n*m := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le h₀
    have hnb := Nat.mul_le_mul_right b (show 1 ≤ n from hn')
    have hne := congrArg (fun t : ℕ => n*t) hb
    have hme := congrArg (fun t : ℕ => n*t) hm
    have hmono := Nat.mul_le_mul_left n h₁
    have hz := Nat.zero_le (a * offsetChoose n (a+1))
    linarith only [adjacent_bin n a, hb, hne, hnb, hmono, hz, hme]
  calc
    _ ≤ 2^256 * (a+1) * offsetChoose n a := bulk hn ha hlo
    _ = 2^256 * ((a+1) * offsetChoose n a) := mul_assoc _ _ _
    _ ≤ 2^256 * (2*n*m) := Nat.mul_le_mul_left _ hf
    _ = _ := by rw [pow_succ (2:ℕ) 256]; ring

end CollatzNaturalClock.BX106a
