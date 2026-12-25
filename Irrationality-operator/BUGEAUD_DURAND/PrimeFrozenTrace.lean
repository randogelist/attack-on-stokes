import BUGEAUD_DURAND.PrimeSpectrum
import BUGEAUD_DURAND.FourierWindow

/-! Exact fixed-window prime denominator Fourier attachment.
The residue cutoff is frozen before separating the prime spectrum.
These identities do not assert small nonzero Fourier moments. -/
namespace BugeaudDurand.PrimeFrozenTrace

open scoped BigOperators
open BugeaudDurand.PrimeDFT BugeaudDurand.PrimeSpectrum
open BugeaudDurand.CyclicCharacter BugeaudDurand.FourierWindow
open BugeaudDurand.ComplexCharacter

noncomputable section

def frozenPrimeHits (M Q B a : ℕ) : Finset ℕ := by
  classical
  exact (primeShell Q).filter (fun p => p*a%M ∈ residueWindow M B 1)

def primeCharacterSum {K : Type*} [Field K] {M : ℕ}
    (Z : RootCharacter K M) (Q n : ℕ) : K :=
  ∑ p ∈ primeShell Q, Z.z^(p*n)

def frozenWindowCoefficient {K : Type*} [Field K] {M : ℕ}
    (Z : RootCharacter K M) (B l : ℕ) : K :=
  ∑ s ∈ residueWindow M B 1, Z.z^(l*(M-s))

theorem BD_character_pow_mod {K : Type*} [Field K] {M : ℕ}
    (Z : RootCharacter K M) (n : ℕ) :
    Z.z^(n%M) = Z.z^n := by
  calc
    _ = Z.z^(n%M)*Z.z^(M*(n/M)) := by rw [pow_mul,Z.period,one_pow,mul_one]
    _ = Z.z^(n%M+M*(n/M)) := by rw [pow_add]
    _ = _ := by rw [Nat.mod_add_div]

/-- Exactly separate the residue phase, using periodicity rather than
invoking a cancellation estimate. -/
theorem BD_prime_phase_factor {K : Type*} [Field K] {M : ℕ}
    (Z : RootCharacter K M) (p a s l : ℕ) (hs : s ≤ M) :
    Z.z^(l*phase M (p*a%M) s) =
      Z.z^(p*(l*a))*Z.z^(l*(M-s)) := by
  calc
    _ = (Z.z^(phase M (p*a%M) s))^l := by rw [← pow_mul,mul_comm l]
    _ = (Z.z^(p*a%M+M-s))^l := by
      unfold phase
      rw [BD_character_pow_mod Z]
    _ = (Z.z^(p*a%M)*Z.z^(M-s))^l := by
      rw [Nat.add_sub_assoc hs,pow_add]
    _ = _ := by
      rw [BD_character_pow_mod Z,mul_pow,← pow_mul,← pow_mul]
      congr 2 <;> ring

/-- Literal bilinear DFT attachment for the prime-only frozen window.
The left-hand count is an exact finite integer before any bound. -/
theorem BD_frozen_prime_trace {K : Type*} [Field K] {M : ℕ}
    (Z : RootCharacter K M) (Q B a : ℕ) (hM : 0 < M) :
    (M:K)*((frozenPrimeHits M Q B a).card:K) =
      ∑ l ∈ Finset.range M,
        primeCharacterSum Z Q (l*a)*frozenWindowCoefficient Z B l := by
  classical
  let S := residueWindow M B 1
  have he (s : ℕ) (hs : s ∈ S) : s < M := by
    unfold S residueWindow at hs
    exact Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  calc
    _ = ∑ p ∈ primeShell Q, if p*a%M ∈ S then (M:K) else 0 := by
      rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      unfold frozenPrimeHits S
      ring
    _ = ∑ p ∈ primeShell Q, ∑ s ∈ S, ∑ l ∈ Finset.range M,
        Z.z^(l*phase M (p*a%M) s) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact (BD_window_reconstruction Z hM (p*a%M) B 1 (Nat.mod_lt _ hM)).symm
    _ = ∑ p ∈ primeShell Q, ∑ s ∈ S, ∑ l ∈ Finset.range M,
        Z.z^(p*(l*a))*Z.z^(l*(M-s)) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro l hl
      exact BD_prime_phase_factor Z p a s l (he s hs).le
    _ = ∑ p ∈ primeShell Q, ∑ l ∈ Finset.range M, ∑ s ∈ S,
        Z.z^(p*(l*a))*Z.z^(l*(M-s)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact Finset.sum_comm
    _ = ∑ l ∈ Finset.range M, ∑ p ∈ primeShell Q, ∑ s ∈ S,
        Z.z^(p*(l*a))*Z.z^(l*(M-s)) :=
      Finset.sum_comm
    _ = _ := by
      unfold primeCharacterSum frozenWindowCoefficient S
      apply Finset.sum_congr rfl
      intro l hl
      simp only [← Finset.mul_sum,← Finset.sum_mul]

/-- Identify the concrete cyclic prime character sum with the
FRONTIER_WITNESS normalized DFT spectrum. -/
theorem BD_prime_character_is_spectrum {M Q : ℕ} (hM : 0 < M)
    (hQ : 2*Q ≤ M) (l : Fin M) :
    primeCharacterSum (complexRootCharacter M hM) Q l.val =
      (↑(Real.sqrt (M:ℝ)):ℂ)*primeSpectrum Q l := by
  classical
  have hs : (↑(Real.sqrt (M:ℝ)):ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by exact_mod_cast hM : (0:ℝ)<M)).ne'
  rw [BD_primeSpectrum_expansion hQ,← mul_assoc,mul_inv_cancel₀ hs,one_mul]
  unfold primeCharacterSum
  apply Finset.sum_congr rfl
  intro p hp
  change Complex.exp (2*(Real.pi:ℂ)*Complex.I/(M:ℂ))^(p*l.val) = _
  rw [← Complex.exp_nat_mul]
  congr 1
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_natCast,Nat.cast_mul]
  have hMC : (M:ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp [hMC] <;> ring

#print axioms BD_character_pow_mod
#print axioms BD_prime_phase_factor
#print axioms BD_frozen_prime_trace
#print axioms BD_prime_character_is_spectrum

end
end BugeaudDurand.PrimeFrozenTrace
