import CXFourthConverse.Spine.Arithmetic

/-!
Square blocks have lengths 2j+1. Summing by parts over these blocks
retains the linear correction to the primitive of the Mangoldt function.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open RHRed

/-- Only integer values of the integrated explicit formula are needed.
    One and the same c must work at all cutoffs. -/
def CenteredPsiEnvelope : Prop :=
  ∃ c : ℝ, ∀ n : ℕ,
    |primeSum n - ((n : ℝ)^2/2 - c*n)| ≤ (n : ℝ)*Real.sqrt n/20 + 4

def evenMass (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n^2), Chebyshev.psi (Real.sqrt k)

private theorem square_cell (n i : ℕ) (hi : i < 2*n+1) :
    Chebyshev.psi (Real.sqrt ((↑(n^2+i) : ℝ))) = Chebyshev.psi n := by
  have he : ⌊Real.sqrt (↑(n^2+i) : ℝ)⌋₊ = n := by
    refine (Nat.floor_eq_iff (Real.sqrt_nonneg _)).mpr ⟨?_, ?_⟩
    · apply Real.le_sqrt_of_sq_le
      exact_mod_cast (show n^2 ≤ n^2+i by omega)
    · apply (Real.sqrt_lt (by positivity) (by positivity)).mpr
      have h : n^2+i < (n+1)^2 := by
        rw [show (n+1)^2 = n^2 + (2*n+1) by ring]
        omega
      exact_mod_cast h
  rw [Chebyshev.psi_eq_psi_coe_floor (Real.sqrt _), he]

private theorem even_step (n : ℕ) :
    evenMass (n+1) = evenMass n + (2*(n : ℝ)+1) * Chebyshev.psi n := by
  unfold evenMass
  rw [show (n+1)^2 = n^2+(2*n+1) by ring, Finset.sum_range_add]
  congr 1
  calc
    _ = ∑ _i ∈ Finset.range (2*n+1), Chebyshev.psi n :=
      Finset.sum_congr rfl fun i hi => square_cell n i (Finset.mem_range.mp hi)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]; push_cast <;> ring

private theorem prime_step (n : ℕ) :
    primeSum (n+1) = primeSum n + Chebyshev.psi n := by
  rw [primeSum_eq_prefix, primeSum_eq_prefix, Finset.sum_range_succ]

theorem even_identity (n : ℕ) :
    evenMass n = (2*(n : ℝ)-1) * primeSum n -
      2 * ∑ k ∈ Finset.range n, primeSum k := by
  induction n with
  | zero => simp [evenMass, primeSum_eq_prefix]
  | succ n ih =>
    rw [even_step, ih, prime_step, Finset.sum_range_succ, Nat.cast_succ]
    ring

private theorem sum_linear (n : ℕ) :
    (∑ k ∈ Finset.range n, (k : ℝ)) = (n : ℝ) * ((n : ℝ)-1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private def model (c : ℝ) (n : ℕ) : ℝ := (n : ℝ)^2/2 - c*n

private theorem model_identity (c : ℝ) (n : ℕ) :
    (2*(n : ℝ)-1) * model c n - 2 * (∑ k ∈ Finset.range n, model c k) =
      (2/3 : ℝ)*(n : ℝ)^3 - c*(n : ℝ)^2 - (n : ℝ)/6 := by
  induction n with
  | zero => simp [model]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    unfold model at ih ⊢
    simp only [Nat.cast_succ]
    linarith only [ih]

/-- At square height n², the even prime powers have exactly the same
linear term as the primitive at n². The error constant here is 3/20. -/
theorem even_bound (c : ℝ) (h : ∀ j : ℕ,
    |primeSum j - ((j : ℝ)^2/2 - c*j)| ≤ (j : ℝ)*Real.sqrt j/20 + 4)
    (n : ℕ) (hn : 1 ≤ n) :
    evenMass n ≤ (2/3 : ℝ)*(n : ℝ)^3 - c*(n : ℝ)^2 +
      (3/20 : ℝ)*(n : ℝ)^2*Real.sqrt n + 16*(n : ℝ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : primeSum n - model c n ≤ (n : ℝ)*Real.sqrt n/20 + 4 :=
    (abs_le.mp (h n)).2
  have hd : (∑ k ∈ Finset.range n, (model c k - primeSum k)) ≤
      ∑ k ∈ Finset.range n, ((k : ℝ)*(Real.sqrt n/20) + 4) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hkn := Real.sqrt_le_sqrt (Nat.cast_le.mpr (Finset.mem_range.mp hk).le :
      (k : ℝ) ≤ n)
    have hmul := mul_le_mul_of_nonneg_left hkn (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    unfold model
    linarith only [(abs_le.mp (h k)).1, hmul]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_linear, Finset.sum_const, nsmul_eq_mul, Finset.card_range] at hd
  have hb := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*(n : ℝ)-1 by linarith)
  rw [even_identity]
  linarith only [model_identity c n, hb, hd, hn',
    mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (Real.sqrt_nonneg (n : ℝ))]

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

end
