import CollatzNaturalClock.main

namespace CollatzNaturalClock.BX106a

open CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 600000

/-- Count in the last i shortcut bits, read backwards and padded by zeros. -/
def suffix (n z i : ℕ) : ℕ := oddCount z n - oddCount z (n-i)

def push (b : ℕ) (u : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => b + u i

theorem suffix_pair (k z i : ℕ) : suffix (2*k) z (2*i) = tailOnes k i z := by
  unfold suffix tailOnes
  rw [Nat.mul_sub_left_distrib]

theorem suffix_lift (z t n : ℕ) :
    suffix (n+1) (z+2^n*t) = push (site (z+2^n*t) n % 2) (suffix n z) := by
  funext i
  cases i with
  | zero => simp [suffix, push]
  | succ i =>
    change (oddCount (z+2^n*t) n + site (z+2^n*t) n % 2) -
        oddCount (z+2^n*t) (Nat.succ n - Nat.succ i) =
      site (z+2^n*t) n % 2 + (oddCount z n - oddCount z (n-i))
    rw [Nat.succ_sub_succ_eq_sub,
      (lift_sites z t n (i := n) le_rfl).1,
      (lift_sites z t n (i := n-i) (Nat.sub_le _ _)).1]
    have := odd_mono z (Nat.sub_le n i)
    omega

private theorem three_odd (n : ℕ) : 3^n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, Nat.mul_mod, ih] <;> rfl

/-- Finite measure form of parity coding. The two lifts realize exactly
    one copy of each last bit. No independence axiom is used. -/
theorem split_bit (n : ℕ) (F : (ℕ → ℕ) → ℕ) :
    (∑ z ∈ Finset.range (2^(n+1)), F (suffix (n+1) z)) =
    ∑ z ∈ Finset.range (2^n), (F (push 0 (suffix n z)) + F (push 1 (suffix n z))) := by
  rw [pow_succ, Nat.mul_two, Finset.sum_range_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro z _
  have h₀ : suffix (n+1) z = push (site z n % 2) (suffix n z) := by
    simpa using suffix_lift z 0 n
  have h₁ : suffix (n+1) (2^n+z) =
      push ((site z n + 3^oddCount z n) % 2) (suffix n z) := by
    have h := suffix_lift z 1 n
    rw [(lift_sites z 1 n (i := n) le_rfl).2] at h
    simpa only [Nat.sub_self, pow_zero, one_mul, mul_one, add_comm z (2^n)] using h
  rw [h₀,h₁]
  have ho := three_odd (oddCount z n)
  by_cases h : site z n % 2 = 0
  · rw [h, show (site z n + 3^oddCount z n) % 2 = 1 by omega]
  · rw [show site z n % 2 = 1 by omega, show (site z n + 3^oddCount z n) % 2 = 0 by omega,
      add_comm]

def walk (k : ℕ) (F : (ℕ → ℕ) → ℕ) : ℕ :=
  ∑ z ∈ Finset.range (4^k), F (suffix (2*k) z)

theorem split_pair (k : ℕ) (F : (ℕ → ℕ) → ℕ) :
    walk (k+1) F =
      walk k (fun u => F (push 0 (push 0 u))) +
      walk k (fun u => F (push 0 (push 1 u))) +
      walk k (fun u => F (push 1 (push 0 u))) +
      walk k (fun u => F (push 1 (push 1 u))) := by
  unfold walk
  have hp (j : ℕ) : (4 : ℕ)^j = 2^(2*j) := (pow_mul 2 2 j).symm
  rw [hp (k+1), hp k, show 2*(k+1) = 2*k+1+1 by omega, split_bit (2*k+1) F]
  let G := fun u : ℕ → ℕ => F (push 0 u) + F (push 1 u)
  change (∑ z ∈ Finset.range (2^(2*k+1)), G (suffix (2*k+1) z)) = _
  rw [split_bit (2*k) G]
  unfold G
  simp only [Finset.sum_add_distrib]
  ac_rfl

theorem unit_of_positive (z n : ℕ) (h : 0 < oddCount z n) : site z n % 3 ≠ 0 := by
  induction n with
  | zero => simp [oddCount] at h
  | succ n ih =>
    rw [oddCount] at h
    change shortcut (site z n) % 3 ≠ 0
    unfold shortcut
    by_cases he : site z n % 2 = 0
    · rw [if_pos he]
      have := ih (by omega)
      omega
    · rw [if_neg he]
      omega

theorem positive_of_nonzero {z n : ℕ} (hz : z < 2^n) (hp : z ≠ 0) : 0 < oddCount z n := by
  by_contra! h
  have h₀ (i : ℕ) : site 0 i = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg shortcut ih
  have he : ∀ i : ℕ, i < n → site 0 i % 2 = site z i % 2 := by
    intro i hi
    have ht := odd_mono z (show i+1 ≤ n from hi)
    rw [oddCount] at ht
    rw [h₀]
    omega
  have hd := parity_dvd (Nat.zero_le z) he
  rw [Nat.sub_zero] at hd
  exact (not_le_of_gt hz) (Nat.le_of_dvd (by omega) hd)

end CollatzNaturalClock.BX106a
