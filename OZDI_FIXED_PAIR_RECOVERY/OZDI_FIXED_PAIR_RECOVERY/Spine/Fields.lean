import OZDI_FIXED_PAIR_RECOVERY.Spine.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Algebra.Polynomial.Coeff

/-! Numerical derivative fields. The second raw sequence starts with order one. -/

noncomputable section
namespace OZDI.FixedPair

def pos (k n : ℕ) := iteratedDeriv n riemannZeta (2 * (k : ℂ) + 1)
def negJet (k n : ℕ) := iteratedDeriv (n+1) riemannZeta (-(2 * (k : ℂ)))

def A (k n : ℕ) : ℂ := (-1 : ℂ)^n * pos k n / (n.factorial : ℂ)
def B (k n : ℕ) : ℂ := negJet k n / ((n+1).factorial : ℂ)

def theta : ℂ := (Real.pi : ℂ)^2
def linearConstant : ℂ :=
  (Real.eulerMascheroniConstant : ℂ) + (Real.log (2 * Real.pi) : ℂ)

def tailField (k u v : ℕ) : Subfield ℂ :=
  Subfield.closure {z | (∃ i : ℕ, u ≤ i ∧ pos k i = z) ∨
    (∃ i : ℕ, v ≤ i + 1 ∧ negJet k i = z)}

def referenceField (k : ℕ) : Subfield ℂ :=
  Subfield.closure {z | z = theta ∨ z = linearConstant ∨
    (∃ j : ℕ, 0 < j ∧ riemannZeta (2 * (j : ℂ) + 1) = z) ∨
    (∃ i : ℕ, pos k i = z)}

theorem pos_mem (k u v i : ℕ) (h : u ≤ i) : pos k i ∈ tailField k u v :=
  Subfield.subset_closure (s := {z | (∃ i : ℕ, u ≤ i ∧ pos k i = z) ∨
    (∃ i : ℕ, v ≤ i + 1 ∧ negJet k i = z)}) (Or.inl ⟨i,h,rfl⟩)

theorem neg_mem (k u v i : ℕ) (h : v ≤ i + 1) : negJet k i ∈ tailField k u v :=
  Subfield.subset_closure (s := {z | (∃ i : ℕ, u ≤ i ∧ pos k i = z) ∨
    (∃ i : ℕ, v ≤ i + 1 ∧ negJet k i = z)}) (Or.inr ⟨i,h,rfl⟩)

theorem tail_le (k u v : ℕ) : tailField k u v ≤ tailField k 0 1 := by
  apply Subfield.closure_le.mpr
  rintro z (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩)
  · exact pos_mem k 0 1 i (Nat.zero_le _)
  · exact neg_mem k 0 1 i (by omega)

theorem A_zero (k : ℕ) : A k 0 = riemannZeta (2 * (k : ℂ) + 1) := by
  simp [A, pos, iteratedDeriv_zero]

theorem B_zero (k : ℕ) : B k 0 = deriv riemannZeta (-(2 * (k : ℂ))) := by
  simp [B, negJet, iteratedDeriv_one]

theorem A_mem (K : Subfield ℂ) (k i : ℕ) (h : pos k i ∈ K) : A k i ∈ K :=
  K.div_mem (K.mul_mem (pow_mem (K.neg_mem K.one_mem) i) h) (natCast_mem K _)

theorem B_mem (K : Subfield ℂ) (k i : ℕ) (h : negJet k i ∈ K) : B k i ∈ K :=
  K.div_mem h (natCast_mem K _)

theorem pos_of_A (K : Subfield ℂ) (k i : ℕ) (h : A k i ∈ K) : pos k i ∈ K := by
  have hf : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hs : (-1 : ℂ)^i ≠ 0 := pow_ne_zero _ (by norm_num)
  have e : pos k i = A k i * (i.factorial : ℂ) / (-1 : ℂ)^i := by
    rw [A, div_mul_cancel₀ _ hf, mul_comm, mul_div_cancel_right₀ _ hs]
  rw [e]
  exact K.div_mem (K.mul_mem h (natCast_mem K _)) (pow_mem (K.neg_mem K.one_mem) _)

theorem neg_of_B (K : Subfield ℂ) (k i : ℕ) (h : B k i ∈ K) : negJet k i ∈ K := by
  have hf : ((i+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i+1)
  have e : negJet k i = B k i * ((i+1).factorial : ℂ) := by
    rw [B, div_mul_cancel₀ _ hf]
  rw [e]
  exact K.mul_mem h (natCast_mem K _)

theorem B_zero_mem (K : Subfield ℂ) (k : ℕ) (hk : 0 < k)
    (ht : theta ∈ K) (h : A k 0 ∈ K) : B k 0 ∈ K := by
  have htwo : (2 : ℂ) ∈ K := by simpa using (natCast_mem K 2)
  rw [A_zero] at h
  rw [B_zero, zeta_slope k hk, mul_pow, pow_mul (Real.pi : ℂ)]
  exact K.div_mem (K.mul_mem (K.mul_mem (pow_mem (K.neg_mem K.one_mem) k)
    (natCast_mem K (2 * k).factorial)) h)
    (K.mul_mem htwo (K.mul_mem (pow_mem htwo _) (pow_mem ht k)))

end OZDI.FixedPair
