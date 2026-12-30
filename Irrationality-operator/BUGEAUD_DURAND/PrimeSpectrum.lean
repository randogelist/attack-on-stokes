import BUGEAUD_DURAND.PrimeDFT

/-! Prime support on the full finite ternary residue grid. The
FRONTIER_WITNESS Gram identity gives exact spectral energy, with no
assumption about distribution of prime denominators. -/
namespace BugeaudDurand.PrimeSpectrum

open scoped BigOperators Matrix
open BugeaudDurand.PrimeDFT

noncomputable section

def primeShell (Q : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico Q (2*Q)).filter Nat.Prime

def primeVector {M : ℕ} (Q : ℕ) (r : Fin M) : ℂ := by
  classical
  exact if r.val ∈ primeShell Q then 1 else 0

def primeColumn (M Q : ℕ) : Matrix (Fin M) (Fin 1) ℂ :=
  Matrix.of fun r _ => primeVector Q r

def primeSpectrum {M : ℕ} (Q : ℕ) (l : Fin M) : ℂ :=
  (fourier (grid M 0)*primeColumn M Q) l 0

theorem BD_primeShell_subset_range (M Q : ℕ) (hM : 2*Q ≤ M) :
    primeShell Q ⊆ Finset.range M := by
  intro p hp
  unfold primeShell at hp
  exact Finset.mem_range.mpr ((Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1).2.trans_le hM)

theorem BD_primeShell_range_filter (M Q : ℕ) (hM : 2*Q ≤ M) :
    (Finset.range M).filter (fun p => p ∈ primeShell Q) = primeShell Q := by
  classical
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨BD_primeShell_subset_range M Q hM h,h⟩⟩

/-- Literal normalized additive prime sum at all cyclic frequencies. -/
theorem BD_primeSpectrum_expansion {M Q : ℕ} (hM : 2*Q ≤ M)
    (l : Fin M) :
    primeSpectrum Q l =
      (↑(Real.sqrt (M:ℝ)):ℂ)⁻¹ *
        (∑ p ∈ primeShell Q,
          Complex.exp (↑(2*Real.pi*(p:ℝ)*((l.val:ℝ)/(M:ℝ)))*Complex.I)) := by
  classical
  let f (p : ℕ) : ℂ :=
    (↑(Real.sqrt (M:ℝ)):ℂ)⁻¹ *
      Complex.exp (↑(2*Real.pi*(p:ℝ)*((l.val:ℝ)/(M:ℝ)))*Complex.I)
  calc
    _ = ∑ p : Fin M, if p.val ∈ primeShell Q then f p.val else 0 := by
      unfold primeSpectrum
      rw [Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h : p.val ∈ primeShell Q <;>
        simp [fourier,grid,primeColumn,primeVector,h,f]
    _ = ∑ p ∈ Finset.range M, if p ∈ primeShell Q then f p else 0 :=
      (Finset.sum_range (n := M) (fun p => if p ∈ primeShell Q then f p else 0)).symm
    _ = ∑ p ∈ primeShell Q, f p := by
      rw [← Finset.sum_filter,BD_primeShell_range_filter M Q hM]
    _ = _ := by unfold f; rw [Finset.mul_sum]

/-- Parseval at the actual prime support: no estimation and no
equidistribution premise enters the identity. -/
theorem BD_primeSpectrum_energy (M Q : ℕ) [NeZero M] (hM : 2*Q ≤ M) :
    (∑ l : Fin M, star (primeSpectrum Q l)*primeSpectrum Q l) =
      ((primeShell Q).card:ℂ) := by
  classical
  have he := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℂ => A 0 0)
    (BD_dft_column_gram M 0 (primeColumn M Q))
  have hg :
      (∑ l : Fin M, star (primeSpectrum Q l)*primeSpectrum Q l) =
      ∑ r : Fin M, star (primeVector Q r)*primeVector Q r := by
    simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,primeSpectrum,
      primeColumn,Matrix.of_apply] using he
  rw [hg]
  calc
    _ = ∑ r : Fin M, if r.val ∈ primeShell Q then (1:ℂ) else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      by_cases h : r.val ∈ primeShell Q <;> simp [primeVector,h]
    _ = ∑ p ∈ Finset.range M, if p ∈ primeShell Q then (1:ℂ) else 0 :=
      (Finset.sum_range (n := M) (fun p => if p ∈ primeShell Q then (1:ℂ) else 0)).symm
    _ = _ := by
      rw [← Finset.sum_filter,BD_primeShell_range_filter M Q hM]
      simp

#print axioms BD_primeSpectrum_expansion
#print axioms BD_primeSpectrum_energy

end
end BugeaudDurand.PrimeSpectrum
