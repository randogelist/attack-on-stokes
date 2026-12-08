import OddZeta.Setup.Params

/-!
# Actual Riemann-zeta readout (port dependency contraction)

The following two declarations are moved unchanged from OddZeta.Final.Cases
of the pinned upstream proof. Keeping the readout separate avoids importing
specialized saddle certificates into the uniform family proof.
-/

namespace OddZeta

/-- `ζ(s)` for a natural `s ≥ 2` is the real number `zetaR s`. -/
theorem riemannZeta_natCast_eq_zetaR {s : ℕ} (hs : 2 ≤ s) :
    riemannZeta (s : ℂ) = (zetaR s : ℂ) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simp; exact_mod_cast hs), zetaR,
    Complex.ofReal_tsum]
  congr 1
  ext m
  push_cast
  rw [Complex.cpow_natCast]

theorem riemannZeta_ne_ratCast_of_irrational {s : ℕ} (hs : 2 ≤ s) (h : Irrational (zetaR s))
    (q : ℚ) : riemannZeta (s : ℂ) ≠ (q : ℂ) := by
  intro hq
  rw [riemannZeta_natCast_eq_zetaR hs] at hq
  apply h
  refine ⟨q, ?_⟩
  exact_mod_cast hq.symm

end OddZeta
