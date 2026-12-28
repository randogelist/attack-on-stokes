import CollatzNaturalClock.NaturalClosure.Spine.Ratio
import CollatzNaturalClock.NaturalClosure.Spine.Uniform

namespace CollatzNaturalClock.BX106e

open CollatzNaturalClock.BX106a CollatzNaturalClock.BX106

set_option autoImplicit false
set_option maxHeartbeats 800000

def coarse : ℕ := 4 * 2^256

/-- Completion inequality in integer form. The normalization is by the uncut length m. -/
def CompletionBound (C : ℕ) : Prop :=
  ∀ n a m d k : ℕ, 1 ≤ k → (10^6 * (k+1))^2 ≤ m → n = m-k →
    Central m d → d ≤ a+k → a ≤ d+k →
      4^n ≤ C*m*(completions n a).card

/-- NC16 with the requested constant. -/
def Sharp : Prop := CompletionBound 13

private theorem geometry {m d q : ℕ}
    (hm : (10^6 * (q+1))^2 ≤ m) (hc : Central m d) :
    10^6 ≤ m-q ∧ 2*q ≤ d ∧ 4*d ≤ m := by
  have hbig : 2000000 ≤ m := by
    calc
      _ ≤ ((10:ℕ)^6)^2 := by decide
      _ ≤ (10^6 * (q+1))^2 := Nat.pow_le_pow_left (by
        have hx := Nat.mul_le_mul_left ((10:ℕ)^6) (show 1 ≤ q+1 by omega)
        simpa only [mul_one] using hx) 2
      _ ≤ _ := hm
  have hq : 8*q ≤ (10:ℕ)^6*(q+1) := Nat.mul_le_mul (by decide) (Nat.le_succ q)
  have h₂ : 2*q ≤ d := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (16:ℕ) by decide)
    calc
      _ = (8*q)^2 := by ring
      _ ≤ _ := (Nat.pow_le_pow_left hq 2).trans (hm.trans hc.2.2)
  have h₄ : 4*d ≤ m := by
    apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    calc
      _ = 16*d^2 := by ring
      _ ≤ 16*(4*m) := Nat.mul_le_mul_left _ hc.2.1
      _ = 64*m := by ring
      _ ≤ m*m := Nat.mul_le_mul_right _ (show 64 ≤ m by omega)
      _ = m^2 := by rw [pow_two]
  refine ⟨?_, h₂, h₄⟩
  change 1000000 ≤ m-q
  omega

/-- A weaker numerical constant in NC16 suffices for both prefix comparisons. -/
theorem coarse_completion : CompletionBound coarse := by
  intro n a m d k _ hm he hc ha₀ ha₁
  obtain ⟨hN,hk,hd⟩ := geometry hm hc
  have hn : 10^6 ≤ n := by rw [he]; exact hN
  have ha : a^2 ≤ 16*n := by
    have hu := Nat.pow_le_pow_left (show 2*a ≤ 3*d by omega) 2
    rw [mul_pow (2:ℕ) a 2, mul_pow (3:ℕ) d 2] at hu
    change 4*a^2 ≤ 9*d^2 at hu
    have hsq := hc.2.1
    omega
  have hlo : n ≤ 256*(a+1)^2 := by
    have hh := Nat.pow_le_pow_left (show d ≤ 2*(a+1) by omega) 2
    rw [mul_pow (2:ℕ) (a+1) 2] at hh
    change d^2 ≤ 4*(a+1)^2 at hh
    have hsq := hc.2.2
    have hsmall : n ≤ 64*(a+1)^2 := by omega
    exact hsmall.trans (Nat.mul_le_mul_right _ (by decide))
  calc
    4^n ≤ 2^257*n*(completions n a).card := reflected_bulk hn ha hlo (reflection n a)
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul
      (show (2:ℕ)^257 ≤ coarse by unfold coarse; decide) (show n ≤ m by omega))

/-- The extra displacement t is charged to the cut, keeping d and m
    unchanged in both the centrality test and the completion estimate. -/
theorem shifted_compare {m d t k e v B C : ℕ}
    (h : CompletionBound C) (hk : 1 ≤ k+t)
    (hm : (10^6 * (k+t+1))^2 ≤ m) (hc : Central m d)
    (hv : 2^e % 3^(2*k) = v % 3^(2*k)) :
    4^(m-t)*fairMass B k v ≤ C*4^k*(m*mass e B (m-t) (d-t) k) := by
  obtain ⟨_,hd,hu⟩ := geometry hm hc
  have hs : m-(k+t)+k = m-t := by omega
  have hcmp := prefix_compare (n := m-(k+t)) (d := d-t) (k := k)
    (m := m) (C := C) (B := B) (by omega) (by omega) hv (by
      intro a h₀ h₁
      exact h (m-(k+t)) a m d (k+t) hk hm rfl hc (by omega) (by omega))
  rw [hs] at hcmp
  exact hcmp

theorem prefix_of_completion {C : ℕ} (h : CompletionBound C) (B : ℕ) :
    Prefix B C 1 := by
  intro k hk v e _ hres
  refine ⟨(10^6 * (k+1))^2, ?_⟩
  intro m d hM hc
  simpa only [Nat.add_zero, Nat.sub_zero] using
    shifted_compare (t := 0) (k := k) (B := B) (m := m) (d := d) h hk hM hc hres

theorem shifted_of_completion {C : ℕ} (h : CompletionBound C) (K : ℕ) :
    BX106g.ShiftedPrefixWith C K (BX106g.onset K) := by
  intro w e t m d _ hv ht htmax hM hc
  have hm : (10^6 * (K+t+1))^2 ≤ m := by
    unfold BX106g.onset at hM
    refine le_trans ?_ hM
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) 2
  exact shifted_compare (t := t) (k := K) (B := 0) h (by omega) hm hc hv

theorem coarse_prefix (B : ℕ) : Prefix B coarse 1 :=
  prefix_of_completion coarse_completion B

theorem coarse_shifted (K : ℕ) : BX106g.ShiftedPrefixWith coarse K (BX106g.onset K) :=
  shifted_of_completion coarse_completion K

theorem sharp_prefix (h : Sharp) (B : ℕ) : Prefix B 13 1 :=
  prefix_of_completion (C := 13) h B

theorem sharp_shifted (h : Sharp) (K : ℕ) : BX106g.ShiftedPrefix K (BX106g.onset K) :=
  shifted_of_completion (C := 13) h K

end CollatzNaturalClock.BX106e
