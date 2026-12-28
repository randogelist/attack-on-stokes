import OddZetaBridge
import ZetaNatSeries
import ZetaSevenCertificates

namespace SimplifiedZeta

/-- Error in a rational harmonic sum at every integer weight at least two. -/
theorem harmonic_error_at_weight (p N : ℕ) (hN : 1 ≤ N) :
    0 ≤ (riemannZeta ((p + 2 : ℕ) : ℂ)).re - (AttackOnZeta.harmonic (p + 2) N : ℝ) ∧
      (riemannZeta ((p + 2 : ℕ) : ℂ)).re - (AttackOnZeta.harmonic (p + 2) N : ℝ) ≤
        1 / ((N : ℝ) * ((N : ℝ) + 1) ^ p) := by
  have hsum : (AttackOnZeta.harmonic (p + 2) N : ℝ) =
      ∑ i ∈ Finset.range N, ZetaNatSeries.reciprocal p i := by
    simp [AttackOnZeta.harmonic, ZetaNatSeries.reciprocal]
  rw [ZetaNatSeries.zeta_re_eq, hsum]
  obtain ⟨hl, hu⟩ := ZetaNatSeries.enclosure_at p N hN
  exact ⟨sub_nonneg.mpr hl, (sub_le_iff_le_add').mpr hu⟩

/-- The rational partial sum in the Farey checker is the weight-seven Hankel input. -/
theorem partialSum_eq_harmonic (N : ℕ) :
    ZetaSevenTailEnclosure.partialSumQ N = AttackOnZeta.harmonic 7 N :=
  (OddZetaBridge.harmonic_seven N).symm

/-- The finite certificate bounds the truncation error for the analytic receiver's ζ(7). -/
theorem harmonic_error (N : ℕ) (hN : 1 ≤ N) :
    0 ≤ AttackOnZeta.oddZeta 3 - (AttackOnZeta.harmonic 7 N : ℝ) ∧
      AttackOnZeta.oddZeta 3 - (AttackOnZeta.harmonic 7 N : ℝ) ≤
        (ZetaSevenTailEnclosure.tailBoundQ N : ℝ) := by
  simpa [AttackOnZeta.oddZeta, ZetaSevenTailEnclosure.tailBoundQ] using
    harmonic_error_at_weight 5 N hN

end SimplifiedZeta
