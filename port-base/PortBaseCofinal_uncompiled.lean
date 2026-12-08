import Solution6r

/-!
# Cofinal odd-zeta irrationality — port candidate, not native verified

The public uniform theorem supplies an irrational odd value in [r+2,6r-1].
Using r = 2*N+3 covers every N, including zero, without a separate Apéry
dependency. The arithmetic adapter uses the actual Riemann zeta function.
-/

namespace PortBase

theorem ODD_ZETA_STRICT_TAIL_IRRATIONALITY :
    ∀ N : ℕ, ∃ k : ℕ, N < k ∧ k ≤ 6 * N + 7 ∧
      Irrational ((riemannZeta ((2 * k + 3 : ℕ) : ℂ)).re) := by
  intro N
  let r : ℕ := 2 * N + 3
  have hr : Odd r := by
    refine ⟨N + 1, ?_⟩
    dsimp [r]
    omega
  have h3 : 3 ≤ r := by dsimp [r]; omega
  obtain ⟨s, hs, hirr⟩ := OddZeta.fam_exists_irrational r hr h3
  simp only [Finset.mem_filter, Finset.mem_Icc] at hs
  obtain ⟨⟨hslo, hshi⟩, hsodd⟩ := hs
  obtain ⟨j, hj⟩ := hsodd
  let k : ℕ := j - 1
  dsimp [r] at hslo hshi
  have hk : N < k := by dsimp [k]; omega
  have hkhi : k ≤ 6 * N + 7 := by dsimp [k]; omega
  have hidx : 2 * k + 3 = s := by dsimp [k]; omega
  have hs2 : 2 ≤ s := by omega
  have hreal : (riemannZeta (s : ℂ)).re = OddZeta.zetaR s := by
    simp only [OddZeta.riemannZeta_natCast_eq_zetaR hs2, Complex.ofReal_re]
  refine ⟨k, hk, hkhi, ?_⟩
  rw [hidx, hreal]
  exact hirr

theorem ODD_ZETA_COFINAL_IRRATIONALITY_A_TIER :
    ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
      Irrational ((riemannZeta ((2 * k + 3 : ℕ) : ℂ)).re) := by
  intro N
  obtain ⟨k, hk, _, hI⟩ := ODD_ZETA_STRICT_TAIL_IRRATIONALITY N
  exact ⟨k, Nat.le_of_lt hk, hI⟩

end PortBase

#print axioms PortBase.ODD_ZETA_COFINAL_IRRATIONALITY_A_TIER
