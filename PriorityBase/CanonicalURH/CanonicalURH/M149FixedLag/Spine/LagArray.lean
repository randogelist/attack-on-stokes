import CanonicalURH.M149FixedLag.Spine.LagInput

/-! Equations (597), (599) and (617). The Fin n index i encodes paper index i+1. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer.FixedLag

/-- I₀ is a sentinel, never used in a nonempty summand. -/
def logInt (a : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | j+1 => -((j+1 : ℕ) : ℤ) * a (j+1) * a 0 ^ j -
      ∑ i ∈ Finset.range j, a (i+1) * a 0 ^ i * logInt a (j-i)
termination_by j => j
decreasing_by omega

theorem logInt_succ (a : ℕ → ℤ) (j : ℕ) :
    logInt a (j+1) = -((j+1 : ℕ) : ℤ) * a (j+1) * a 0 ^ j -
      ∑ i ∈ Finset.range j, a (i+1) * a 0 ^ i * logInt a (j-i) := by
  rw [logInt]

theorem logInt_one (a : ℕ → ℤ) : logInt a 1 = -a 1 := by
  simpa using logInt_succ a 0

/-- Recursion only reads coefficients through the requested degree. -/
theorem logInt_congr (a b : ℕ → ℤ) (j : ℕ) (h : ∀ i ≤ j, a i = b i) :
    logInt a j = logInt b j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => simp only [logInt]
    | succ k =>
      rw [logInt_succ, logInt_succ, h (k+1) le_rfl, h 0 (Nat.zero_le _)]
      apply congrArg (fun z : ℤ => -((k+1 : ℕ) : ℤ) * b (k+1) * b 0 ^ k - z)
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hik := Finset.mem_range.mp hi
      rw [h (i+1) (by omega), ih (k-i) (by omega) (fun u hu => h u (by omega))]

/-- Homogenized binomial average with rational parameter x/y, multiplied by y^n. -/
def mixed (a : ℕ → ℤ) (n : ℕ) (x y : ℤ) : ℤ :=
  ∑ j ∈ Finset.range (n+1), (Nat.choose n j : ℤ) * x^j * (y-x)^(n-j) *
    logInt a j * a 0 ^ (n-j)

theorem mixed_one (a : ℕ → ℤ) (n : ℕ) : mixed a n 1 1 = logInt a n := by
  unfold mixed
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
  · simp
  · intro j hj hne
    have hj' := Finset.mem_range.mp hj
    have hn : n - j ≠ 0 := by omega
    simp [zero_pow hn]

def Sign601 (a : ArrayRow) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, 0 < a n 0 ∧ 2 * logInt (a n) n < (n : ℤ) * a n 0 ^ n

/-- Assemble the scaled system without integer division. -/
structure Packet (n : ℕ) where
  scale : ℤ
  w : Fin n → ℤ

def pack (a : ℕ → ℤ) (n : ℕ) : Packet n where
  scale := a 0 ^ n
  w i := logInt a (i.val+1) * a 0 ^ (n-(i.val+1))

namespace Packet
variable {n : ℕ} (d : Packet n)

/-- T_{i,k}=w_{i-k} in one-based notation, with no diagonal entry. -/
def T : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k =>
  if h : k.val < i.val then d.w ⟨i.val-k.val-1, by omega⟩ else 0

def penalty : ℤ := (n : ℤ) * d.scale ^ 2

def K : Matrix (Fin n) (Fin n) ℤ :=
  d.penalty • (1 : Matrix (Fin n) (Fin n) ℤ) + d.T * d.T.transpose

def determinant (l : ℕ) : ℤ :=
  Matrix.det (d.K - (l : ℤ) • Matrix.vecMulVec d.w d.w)

theorem zero_on_or_above (i k : Fin n) (h : i.val ≤ k.val) : d.T i k = 0 := by
  simp only [T, Matrix.of_apply, dif_neg (not_lt_of_ge h)]

end Packet

def ell (n : ℕ) : ℕ := Nat.clog 2 n

def valid (a : ArrayRow) (n : ℕ) : Prop := 0 < n ∧ 0 < a n 0

def D617 (a : ArrayRow) (n : ℕ) : ℤ :=
  (pack (a n) n).determinant (ell n)

def Pass (a : ArrayRow) (n : ℕ) : Prop := valid a n ∧ 0 < D617 a n

def DetCofinal (a : ArrayRow) : Prop := ∀ N : ℕ, ∃ n ≥ N, Pass a n

def DetTail (a : ArrayRow) : Prop := ∃ N : ℕ, ∀ n ≥ N, Pass a n

theorem tail_cofinal {a : ArrayRow} (h : DetTail a) : DetCofinal a := by
  obtain ⟨N,hN⟩ := h
  exact fun M => ⟨max M N, le_max_left _ _, hN _ (le_max_right _ _)⟩

theorem invalid_fails {a : ArrayRow} {n : ℕ} (h : a n 0 ≤ 0) : ¬ Pass a n :=
  fun hp => (not_lt_of_ge h) hp.1.2

theorem penalty_pos {a : ArrayRow} {n : ℕ} (h : valid a n) :
    0 < (pack (a n) n).penalty := by
  have hn : 0 < (n : ℤ) := by exact_mod_cast h.1
  exact mul_pos hn (pow_pos (pow_pos h.2 n) 2)

end UniversalRHTransfer.FixedLag
end
