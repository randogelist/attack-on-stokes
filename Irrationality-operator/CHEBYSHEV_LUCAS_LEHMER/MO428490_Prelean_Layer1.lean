import OMAStatements.S_mo_428490
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
MO-428490 pre-Lean Layer 1.
Static source candidate only. Not compiled by Leaner-04.
This file is self-contained with respect to the public statement module.
-/

namespace OMA.MO428490_Prelean_Layer1

/-- Identify the public V recurrence with native Vieta–Lucas C evaluation. -/
theorem V_eq_C_eval (n : ℕ) (c : ℤ) :
    OMA.S_mo_428490.V n c =
      (Polynomial.Chebyshev.C ℤ (n : ℤ)).eval c := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp [OMA.S_mo_428490.V, Polynomial.Chebyshev.C_zero]
  | one =>
      simp [OMA.S_mo_428490.V, Polynomial.Chebyshev.C_one]
  | more n h₁ h₂ =>
      simp [OMA.S_mo_428490.V, h₁, h₂,
        Polynomial.Chebyshev.C_add_two]

/-- Chebyshev composition for the exact public recurrence V. -/
theorem V_comp (i j : ℕ) (c : ℤ) :
    OMA.S_mo_428490.V j (OMA.S_mo_428490.V i c) =
      OMA.S_mo_428490.V (i * j) c := by
  rw [V_eq_C_eval, V_eq_C_eval, V_eq_C_eval]
  have h := congrArg (fun P : Polynomial ℤ => P.eval c)
    (Polynomial.Chebyshev.C_mul ℤ (j : ℤ) (i : ℤ))
  simpa [Polynomial.eval_comp, Int.mul_comm] using h.symm

/-- Lucas sequence U(P=c,Q=1), with U₀=0 and U₁=1. -/
def lucasU : ℕ → ℤ → ℤ
  | 0, _ => 0
  | 1, _ => 1
  | n + 2, c => c * lucasU (n + 1) c - lucasU n c

@[simp] theorem lucasU_zero (c : ℤ) : lucasU 0 c = 0 := rfl
@[simp] theorem lucasU_one (c : ℤ) : lucasU 1 c = 1 := rfl

theorem lucasU_step (n : ℕ) (c : ℤ) :
    lucasU (n + 2) c = c * lucasU (n + 1) c - lucasU n c := rfl

/-- The recursive Lucas sequence is native rescaled Chebyshev S at index n-1. -/
theorem lucasU_eq_S_eval (n : ℕ) (c : ℤ) :
    lucasU n c =
      (Polynomial.Chebyshev.S ℤ ((n : ℤ) - 1)).eval c := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp [lucasU, Polynomial.Chebyshev.S_neg_one]
  | one =>
      simp [lucasU, Polynomial.Chebyshev.S_zero]
  | more n h₁ h₂ =>
      rw [lucasU_step, h₁, h₂]
      have h := congrArg (fun P : Polynomial ℤ => P.eval c)
        (Polynomial.Chebyshev.S_add_two ℤ ((n : ℤ) - 1))
      have hleft : ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 := by omega
      have hmid : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
      rw [hleft, hmid] at h
      simpa [Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_X] using h

/-- Native Chebyshev C product identity, evaluated at c. -/
theorem V_trace_add (m n : ℕ) (c : ℤ) (hn : n ≤ m) :
    OMA.S_mo_428490.V (m+n) c + OMA.S_mo_428490.V (m-n) c =
      OMA.S_mo_428490.V m c * OMA.S_mo_428490.V n c := by
  have h := congrArg (fun P : Polynomial ℤ => P.eval c)
    (Polynomial.Chebyshev.C_mul_C ℤ (m : ℤ) (n : ℤ))
  have hmn : (m : ℤ) - (n : ℤ) = ((m-n : ℕ) : ℤ) := by omega
  simpa [Polynomial.eval_add, Polynomial.eval_mul,
    V_eq_C_eval, hmn] using h.symm

/-- Iterating the public S recurrence from V(b,c) computes V(b^(i+1),c). -/
theorem iteration_trace (a s0 c : ℤ) (i : ℕ)
    (hseed : s0 = OMA.S_mo_428490.V a.natAbs c) :
    OMA.S_mo_428490.S a s0 i =
      OMA.S_mo_428490.V (a.natAbs ^ (i+1)) c := by
  induction i with
  | zero =>
      simp [OMA.S_mo_428490.S, hseed]
  | succ i ih =>
      calc
        OMA.S_mo_428490.S a s0 (i+1)
            = OMA.S_mo_428490.V a.natAbs
                (OMA.S_mo_428490.V (a.natAbs ^ (i+1)) c) := by
                  simp [OMA.S_mo_428490.S, ih]
        _ = OMA.S_mo_428490.V (a.natAbs ^ (i+1) * a.natAbs) c :=
              V_comp (a.natAbs ^ (i+1)) a.natAbs c
        _ = OMA.S_mo_428490.V (a.natAbs ^ (i+2)) c := by
              rw [pow_succ]


/-- Polynomial trace-difference factorization in native C/S coordinates. -/
theorem C_trace_difference (m : ℤ) (n : ℕ) :
    Polynomial.Chebyshev.C ℤ (m + (n : ℤ)) -
      Polynomial.Chebyshev.C ℤ (m - (n : ℤ)) =
    ((Polynomial.X : Polynomial ℤ) ^ 2 - 4) *
      Polynomial.Chebyshev.S ℤ (m - 1) *
      Polynomial.Chebyshev.S ℤ ((n : ℤ) - 1) := by
  induction n using Nat.twoStepInduction with
  | zero =>
      simp [Polynomial.Chebyshev.S_neg_one]
  | one =>
      have h₁ := Polynomial.Chebyshev.C_eq_S_sub_X_mul_S ℤ (m + 1)
      have h₂ := Polynomial.Chebyshev.C_eq_S_sub_X_mul_S ℤ (m - 1)
      rw [h₁, h₂, Polynomial.Chebyshev.S_add_one,
        Polynomial.Chebyshev.S_eq]
      simp only [Polynomial.Chebyshev.S_zero, mul_one]
      ring
  | more n ih₁ ih₂ =>
      have hC₁ := Polynomial.Chebyshev.C_add_two ℤ (m + (n : ℤ))
      have hC₂ := Polynomial.Chebyshev.C_add_two ℤ (m - (n : ℤ) - 2)
      have hS := Polynomial.Chebyshev.S_add_two ℤ ((n : ℤ) - 1)
      have hS₁ : ((n : ℤ) - 1) + 2 = (n : ℤ) + 1 := by ring
      have hS₂ : ((n : ℤ) - 1) + 1 = (n : ℤ) := by ring
      rw [hS₁, hS₂] at hS
      linear_combination (norm := ring_nf)
        (Polynomial.X : Polynomial ℤ) * ih₁ - ih₂ + hC₁ - hC₂ -
          ((Polynomial.X : Polynomial ℤ)^2 - 4) *
            Polynomial.Chebyshev.S ℤ (m - 1) * hS

/-- Evaluation gives the exact Lucas-factor identity with Uₙ=Sₙ₋₁. -/
theorem V_trace_difference (m n : ℕ) (c : ℤ) (hn : n ≤ m) :
    OMA.S_mo_428490.V (m+n) c - OMA.S_mo_428490.V (m-n) c =
      (c^2-4) * lucasU m c * lucasU n c := by
  have h := congrArg (fun P : Polynomial ℤ => P.eval c)
    (C_trace_difference (m : ℤ) n)
  have hmn : (m : ℤ) - (n : ℤ) = ((m-n : ℕ) : ℤ) := by omega
  simpa [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, V_eq_C_eval, lucasU_eq_S_eval, hmn] using h


/-- The exact public-test/Lucas-product equivalence, parameterized by
the quotient, index, and power identities for one signed-base case. -/
theorem public_test_iff_lucas_product
    (a s0 c m : ℤ) (p M k A B n : ℕ)
    (hseed : s0 = OMA.S_mo_428490.V a.natAbs c)
    (hpower : a.natAbs ^ (p - 1 + 1) = M)
    (hidx : OMA.S_mo_428490.idx a m = k)
    (hsum : A + B = M)
    (hdiff : A - B = k)
    (hBA : B ≤ A)
    (hN : OMA.S_mo_428490.N a p = (n : ℤ))
    (hcop : IsCoprime (n : ℤ) (c^2 - 4)) :
    OMA.S_mo_428490.test a s0 c m p ↔
      (n : ℤ) ∣ lucasU A c * lucasU B c := by
  have hmodEq (x y : ℤ) :
      (x ≡ y [ZMOD (n : ℤ)]) ↔ (n : ℤ) ∣ x - y := by
    constructor
    · intro h
      exact Int.modEq_iff_dvd.mp h.symm
    · intro h
      exact (Int.modEq_iff_dvd.mpr h).symm
  have htrace :
      OMA.S_mo_428490.V M c - OMA.S_mo_428490.V k c =
        (c^2 - 4) * lucasU A c * lucasU B c := by
    rw [← hsum, ← hdiff]
    exact V_trace_difference A B c hBA
  unfold OMA.S_mo_428490.test
  rw [iteration_trace a s0 c (p-1) hseed, hpower, hidx, hN, hmodEq]
  constructor
  · intro h
    apply hcop.dvd_of_dvd_mul_left
    simpa [htrace, mul_assoc] using h
  · intro h
    have h' : (n : ℤ) ∣ (c^2 - 4) * (lucasU A c * lucasU B c) :=
      dvd_mul_of_dvd_right h (c^2 - 4)
    simpa [htrace, mul_assoc] using h'


/-- Canonical half-sum and half-difference indices for a trace split. -/
def splitA (M k : ℕ) : ℕ := (M+k)/2
def splitB (M k : ℕ) : ℕ := (M-k)/2

theorem splitA_add_splitB (M k : ℕ) (hk : k ≤ M)
    (hparity : M % 2 = k % 2) :
    splitA M k + splitB M k = M := by
  simp [splitA, splitB]
  omega

theorem splitA_sub_splitB (M k : ℕ) (hk : k ≤ M)
    (hparity : M % 2 = k % 2) :
    splitA M k - splitB M k = k := by
  simp [splitA, splitB]
  omega

theorem splitB_le_splitA (M k : ℕ) (hk : k ≤ M)
    (hparity : M % 2 = k % 2) :
    splitB M k ≤ splitA M k := by
  simp [splitA, splitB]
  omega

/-- Pack exact split arithmetic to prevent swapping or losing side conditions. -/
structure LucasTraceSplit (M k : ℕ) where
  A : ℕ
  B : ℕ
  sum_eq : A + B = M
  diff_eq : A - B = k
  B_le_A : B ≤ A

def canonicalSplit (M k : ℕ) (hk : k ≤ M)
    (hparity : M % 2 = k % 2) : LucasTraceSplit M k :=
  ⟨splitA M k, splitB M k,
    splitA_add_splitB M k hk hparity,
    splitA_sub_splitB M k hk hparity,
    splitB_le_splitA M k hk hparity⟩

/-- E13 interface using a packaged arithmetic split. -/
theorem public_test_iff_lucas_product_of_split
    (a s0 c m : ℤ) (p M k n : ℕ)
    (hseed : s0 = OMA.S_mo_428490.V a.natAbs c)
    (hpower : a.natAbs ^ (p - 1 + 1) = M)
    (hidx : OMA.S_mo_428490.idx a m = k)
    (hN : OMA.S_mo_428490.N a p = (n : ℤ))
    (hcop : IsCoprime (n : ℤ) (c^2 - 4))
    (split : LucasTraceSplit M k) :
    OMA.S_mo_428490.test a s0 c m p ↔
      (n : ℤ) ∣ lucasU split.A c * lucasU split.B c := by
  exact public_test_iff_lucas_product a s0 c m p M k split.A split.B n
    hseed hpower hidx split.sum_eq split.diff_eq split.B_le_A hN hcop


/-- Canonical half-sum and half-difference indices for a trace split. -/
def splitA (M k : ℕ) : ℕ := (M+k)/2
def splitB (M k : ℕ) : ℕ := (M-k)/2

theorem splitA_add_splitB (M k : ℕ) (hk : k ≤ M)
    (hparity : M % 2 = k % 2) :
    splitA M k + splitB M k = M := by
  simp [splitA, splitB]
  omega

theorem splitA_sub_splitB (M k : ℕ) (hk : k ≤ M)
    (hparity : M % 2 = k % 2) :
    splitA M k - splitB M k = k := by
  simp [splitA, splitB]
  omega

theorem splitB_le_splitA (M k : ℕ) (hk : k ≤ M)
    (hparity : M % 2 = k % 2) :
    splitB M k ≤ splitA M k := by
  simp [splitA, splitB]
  omega

/-- Pack exact split arithmetic to prevent swapping or losing side conditions. -/
structure LucasTraceSplit (M k : ℕ) where
  A : ℕ
  B : ℕ
  sum_eq : A + B = M
  diff_eq : A - B = k
  B_le_A : B ≤ A

def canonicalSplit (M k : ℕ) (hk : k ≤ M)
    (hparity : M % 2 = k % 2) : LucasTraceSplit M k :=
  ⟨splitA M k, splitB M k,
    splitA_add_splitB M k hk hparity,
    splitA_sub_splitB M k hk hparity,
    splitB_le_splitA M k hk hparity⟩

/-- E13 interface using a packaged arithmetic split. -/
theorem public_test_iff_lucas_product_of_split
    (a s0 c m : ℤ) (p M k n : ℕ)
    (hseed : s0 = OMA.S_mo_428490.V a.natAbs c)
    (hpower : a.natAbs ^ (p - 1 + 1) = M)
    (hidx : OMA.S_mo_428490.idx a m = k)
    (hN : OMA.S_mo_428490.N a p = (n : ℤ))
    (hcop : IsCoprime (n : ℤ) (c^2 - 4))
    (split : LucasTraceSplit M k) :
    OMA.S_mo_428490.test a s0 c m p ↔
      (n : ℤ) ∣ lucasU split.A c * lucasU split.B c := by
  exact public_test_iff_lucas_product a s0 c m p M k split.A split.B n
    hseed hpower hidx split.sum_eq split.diff_eq split.B_le_A hN hcop

end OMA.MO428490_Prelean_Layer1
