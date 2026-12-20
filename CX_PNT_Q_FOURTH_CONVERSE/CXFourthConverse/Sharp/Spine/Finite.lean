import CXFourthConverse.Sharp.Spine.Prefix

/-!
Kernel-oriented finite sums. The gcd test is used in only one direction.
Omitting a prime can only decrease the lower bound. Restrict its use to
p ≤ 961² so every composite survivor would have a factor at most 961.
-/

set_option autoImplicit false

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.FiniteCheck

def score (p : ℕ) : ℕ :=
  if 2 ≤ p ∧ p ≤ 923521 ∧ Nat.gcd p (Nat.factorial (min 961 (p-1))) = 1
  then (p^128).log2 else 0

theorem score_le (p : ℕ) : score p ≤ bits p := by
  unfold score
  split_ifs with h
  · obtain ⟨hl, hu, hg⟩ := h
    have hp : p.Prime := by
      by_contra hn
      have hs := Nat.minFac_sq_le_self (show 0 < p by omega) hn
      have hb : p.minFac ≤ 961 := by
        by_contra! hbig
        have hmul := Nat.mul_le_mul (show 962 ≤ p.minFac from hbig)
          (show 962 ≤ p.minFac from hbig)
        rw [sq] at hs
        omega
      have ht := (Nat.not_prime_iff_minFac_lt hl).mp hn
      have hd : p.minFac ∣ Nat.factorial (min 961 (p-1)) :=
        Nat.dvd_factorial (Nat.minFac_pos p) (le_min hb (by omega))
      have hdiv := Nat.dvd_gcd (Nat.minFac_dvd p) hd
      rw [hg] at hdiv
      exact (Nat.minFac_prime (by omega : p ≠ 1)).not_dvd_one hdiv
    simp [bits, hp]
  · exact Nat.zero_le _

/-- Bounded recursion depth for each block and for the block index. -/
def scan (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => scan f a i + f (a+i)

private theorem scan_eq (f : ℕ → ℕ) (a n : ℕ) :
    scan f a n = ∑ i ∈ Finset.range n, f (a+i) := by
  induction n with
  | zero => simp [scan]
  | succ n ih => rw [scan, Finset.sum_range_succ, ih]

def blocks (f : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => blocks f a j + scan f (a+512*j) 512

private theorem blocks_eq (f : ℕ → ℕ) (a j : ℕ) :
    blocks f a j = ∑ i ∈ Finset.range (512*j), f (a+i) := by
  induction j with
  | zero => simp [blocks]
  | succ j ih =>
    rw [blocks, ih, scan_eq, Nat.mul_succ, Finset.sum_range_add]
    simp only [Nat.add_assoc]

def segment (f : ℕ → ℕ) (a n : ℕ) : ℕ :=
  blocks f a (n/512) + scan f (a+512*(n/512)) (n%512)

theorem segment_eq (f : ℕ → ℕ) (a n : ℕ) :
    segment f a n = ∑ i ∈ Finset.range n, f (a+i) := by
  rw [segment, blocks_eq, scan_eq]
  have he := Finset.sum_range_add (fun i => f (a+i)) (512*(n/512)) (n%512)
  rw [Nat.div_add_mod] at he
  simpa only [Nat.add_assoc] using he.symm

def moment (p : ℕ) : ℕ := p * score p

def Row (N x y : ℕ) : Prop :=
  (∑ p ∈ Finset.range N, score p) = x ∧ (∑ p ∈ Finset.range N, moment p) = y

theorem row_zero : Row 0 0 0 := by simp [Row]

private theorem extend_sum (f : ℕ → ℕ) {A N x x' : ℕ} (h : A ≤ N)
    (h0 : (∑ p ∈ Finset.range A, f p) = x)
    (h1 : x + segment f A (N-A) = x') : (∑ p ∈ Finset.range N, f p) = x' := by
  rw [segment_eq, ← h0, ← Finset.sum_range_add, Nat.add_sub_of_le h] at h1
  exact h1

theorem extend_row {A N x y x' y' : ℕ} (h : Row A x y) (hle : A ≤ N)
    (hx : x + segment score A (N-A) = x')
    (hy : y + segment moment A (N-A) = y') : Row N x' y' :=
  ⟨extend_sum score hle h.1 hx, extend_sum moment hle h.2 hy⟩

theorem good_of_row {m x y : ℕ} (h : Row (m^4) x y)
    (hw : 128000 * 500 * m^8 + 693147*y ≤
      693147 * (m^4*x) + 128000 * 917 * m^6) : GoodRow m := by
  let N := m^4
  have hc : N*x ≤ bitSum N + y := by
    rw [← h.1, ← h.2, bitSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hpn : p ≤ N := (Finset.mem_range.mp hp).le
    calc
      N * score p = (N-p) * score p + moment p := by
        rw [moment, ← Nat.add_mul, Nat.sub_add_cancel hpn]
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (score_le p)) _
  unfold GoodRow
  dsimp only [N] at hc
  omega

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.FiniteCheck
