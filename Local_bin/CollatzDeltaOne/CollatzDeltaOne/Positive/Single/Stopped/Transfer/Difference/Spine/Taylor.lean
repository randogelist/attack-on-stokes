import Mathlib

/-!
Taylor coefficients at 1 for a difference of weighted power sums.
The first nonzero coefficient determines the exact power of three
after substituting 4^(3^(r-1)) whenever r exceeds its valuation.
All divisions needed for the argument are avoided in the integer ring.
-/
namespace CollatzDeltaOne.Positive.Single.Steering
open Finset
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {p : ℕ}

def evalDiff (a b : Fin p → ℕ) (X : ℤ) : ℤ :=
  ∑ i : Fin p, (3:ℤ)^i.val * (X^(a i) - X^(b i))

def coeffDiff (a b : Fin p → ℕ) (h : ℕ) : ℤ :=
  ∑ i : Fin p, (3:ℤ)^i.val *
    ((Nat.choose (a i) h : ℤ) - (Nat.choose (b i) h : ℤ))

private theorem padded_binomial (x : ℤ) {n N : ℕ} (hn : n < N) :
    (1+x)^n = ∑ h ∈ range N, (Nat.choose n h : ℤ) * x^h := by
  calc
    _ = ∑ h ∈ range (n+1), (Nat.choose n h : ℤ) * x^h := by
      rw [add_comm (1:ℤ) x, add_pow]
      refine sum_congr rfl ?_
      intro h _
      rw [one_pow, mul_one, mul_comm]
    _ = _ := by
      refine sum_subset (range_mono (Nat.succ_le_of_lt hn)) ?_
      intro h _ hnot
      have hh : n < h := by rw [mem_range] at hnot; omega
      simp [Nat.choose_eq_zero_of_lt hh]

theorem taylor_expansion (a b : Fin p → ℕ) (x : ℤ) {N : ℕ}
    (ha : ∀ i, a i < N) (hb : ∀ i, b i < N) :
    evalDiff a b (1+x) = ∑ h ∈ range N, coeffDiff a b h * x^h := by
  unfold evalDiff coeffDiff
  calc
    _ = ∑ i : Fin p, ∑ h ∈ range N, (3:ℤ)^i.val *
        ((Nat.choose (a i) h : ℤ) - (Nat.choose (b i) h : ℤ)) * x^h := by
      refine sum_congr rfl ?_
      intro i _
      rw [padded_binomial x (ha i), padded_binomial x (hb i),
        ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl ?_
      intro h _
      ring
    _ = _ := by
      rw [sum_comm]
      simp only [sum_mul]

/-- Every term after the leading one contains the full factor x^(d+1). -/
theorem taylor_remainder (a b : Fin p → ℕ) (x : ℤ) {d : ℕ}
    (hz : ∀ h : ℕ, h < d → coeffDiff a b h = 0) :
    ∃ q : ℤ, evalDiff a b (1+x) = coeffDiff a b d * x^d + x^(d+1)*q := by
  let n := (∑ i, a i) + (∑ i, b i)
  have ha (i : Fin p) : a i < d+1+n := by
    have hl : a i ≤ ∑ j, a j :=
      single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold n
    omega
  have hb (i : Fin p) : b i < d+1+n := by
    have hl : b i ≤ ∑ j, b j :=
      single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)
    unfold n
    omega
  have hl : (∑ h ∈ range d, coeffDiff a b h * x^h) = 0 := by
    refine sum_eq_zero ?_
    intro h hh
    rw [hz h (mem_range.mp hh), zero_mul]
  refine ⟨∑ j ∈ range n, coeffDiff a b (d+1+j) * x^j, ?_⟩
  rw [taylor_expansion a b x ha hb, sum_range_add, sum_range_succ, hl, zero_add]
  refine congrArg (fun z : ℤ => coeffDiff a b d * x^d + z) ?_
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro j _
  rw [pow_add x (d+1) j]
  ring

private theorem four_cube_lift (n : ℕ) :
    ∃ v : ℤ, (4:ℤ)^((3:ℕ)^n) = 1 + (3:ℤ)^(n+1) * (1 + 3*v) := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨v + (3:ℤ)^n * (1+3*v)^2 + ((3:ℤ)^n)^2 * (1+3*v)^3, ?_⟩
    rw [pow_succ (3:ℕ) n, pow_mul, hv, pow_succ (3:ℤ) (n+1), pow_succ (3:ℤ) n]
    ring

private theorem unit_power (v : ℤ) (d : ℕ) :
    ∃ t : ℤ, (1+3*v)^d = 1+3*t := by
  induction d with
  | zero => exact ⟨0, by norm_num⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨v+t+3*v*t, ?_⟩
    rw [pow_succ, ht]
    ring

/-- The factor left after removing 3^(c+d*r) is congruent to u modulo 3.
Here r>c suffices even when d=0. -/
theorem taylor_unit (a b : Fin p → ℕ) {c d r : ℕ} {u : ℤ}
    (hz : ∀ h : ℕ, h < d → coeffDiff a b h = 0)
    (hc : coeffDiff a b d = (3:ℤ)^c * u)
    (hcr : c < r) (hr : 1 ≤ r) :
    ∃ k : ℤ, evalDiff a b ((4:ℤ)^((3:ℕ)^(r-1))) = (3:ℤ)^(c+d*r) * (u+3*k) := by
  obtain ⟨v,hv⟩ := four_cube_lift (r-1)
  rw [Nat.sub_add_cancel hr] at hv
  let x := (3:ℤ)^r * (1+3*v)
  obtain ⟨q,hq⟩ := taylor_remainder a b x hz
  obtain ⟨t,ht⟩ := unit_power v d
  have hx : x^d = (3:ℤ)^(d*r) * (1+3*t) := by
    unfold x
    rw [mul_pow, ← pow_mul, Nat.mul_comm r d, ht]
  let j := r-c-1
  have he : r = c+(j+1) := by unfold j; omega
  have hx' : x = (3:ℤ)^c * (3 * ((3:ℤ)^j * (1+3*v))) := by
    unfold x
    rw [he, pow_add, pow_succ (3:ℤ) j]
    ring
  refine ⟨u*t + (1+3*t) * ((3:ℤ)^j * (1+3*v)) * q, ?_⟩
  rw [hv]
  change evalDiff a b (1+x) = _
  rw [hq, hc, pow_succ x d, hx, hx', pow_add (3:ℤ) c (d*r)]
  ring

theorem taylor_lift (a b : Fin p → ℕ) {c d r : ℕ} {u : ℤ}
    (hz : ∀ h : ℕ, h < d → coeffDiff a b h = 0)
    (hc : coeffDiff a b d = (3:ℤ)^c * u) (hu : u % 3 ≠ 0)
    (hcr : c < r) (hr : 1 ≤ r) :
    ∃ w : ℤ, w % 3 ≠ 0 ∧
      evalDiff a b ((4:ℤ)^((3:ℕ)^(r-1))) = (3:ℤ)^(c+d*r) * w := by
  obtain ⟨k,hk⟩ := taylor_unit a b hz hc hcr hr
  exact ⟨u+3*k, by omega, hk⟩

end CollatzDeltaOne.Positive.Single.Steering
