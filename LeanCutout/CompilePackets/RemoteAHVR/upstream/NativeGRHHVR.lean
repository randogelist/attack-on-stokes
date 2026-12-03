import TextbookDirichletGRH

namespace NativeGRHHVR

open CayleyGRHStrong

/-- A hypothetical slit-theta zero gives a centered zero. Evenness lets us
choose the root with positive real part. One of the completed factors at
this point would then give an ordinary L-zero for χ or its inverse. -/
theorem slitZeroFree_of_primitiveRightNonvanishing
    (h : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N), χ.IsPrimitive →
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s ≠ 0) :
    GeneralizedCompletedPairSlitThetaCriticalZeroFree := by
  intro N _ χ hχ z hzdom hzslit hzero
  rcases hzdom with ⟨w, hwstrip, rfl⟩
  have hw : centeredCompletedDirichletPair χ w = 0 :=
    (COMPLETED_PAIR_SLIT_THETA_SQUARE_ZERO_IFF χ w).1 hzero
  have he : w.re ≠ 0 := (SQUARE_MEM_SLIT_PLANE_IFF_RE_NE_ZERO w).1 hzslit
  have exclude (v : ℂ) (hvpos : 0 < v.re) (hvlt : v.re < 1 / 2)
      (hz : centeredCompletedDirichletPair χ v = 0) : False := by
    let s : ℂ := (1 / 2 : ℂ) + v
    have hre : s.re = 1 / 2 + v.re := by
      norm_num [s, Complex.add_re]
    have hright : 1 / 2 < s.re := by linarith
    have hleft : s.re < 1 := by linarith
    have hpos : 0 < s.re := by linarith
    have hp : completedDirichletPair χ s = 0 :=
      (PRIMITIVE_CENTERED_COMPLETED_PAIR_ZERO_IFF_PAIR_ZERO hχ v).1 hz
    rcases (COMPLETED_DIRICHLET_PAIR_EQ_ZERO_IFF χ s).1 hp with hc | hc
    · exact h N χ hχ s hright hleft
        ((LFUNCTION_EQ_ZERO_IFF_COMPLETED_LFUNCTION_EQ_ZERO_OF_RE_POS χ hpos).2 hc)
    · exact h N χ⁻¹ (primitive_inv hχ) s hright hleft
        ((LFUNCTION_EQ_ZERO_IFF_COMPLETED_LFUNCTION_EQ_ZERO_OF_RE_POS χ⁻¹ hpos).2 hc)
  rcases lt_or_gt_of_ne he with hneg | hpos
  · apply exclude (-w)
    · simpa only [Complex.neg_re, neg_pos] using hneg
    · rw [Complex.neg_re]
      linarith [hwstrip.1]
    · exact (CENTERED_COMPLETED_DIRICHLET_PAIR_EVEN χ w).trans hw
  · exact exclude w hpos hwstrip.2 hw

/-- Pass through the square/slit criterion for primitive characters and
the nonvanishing change-of-level Euler factors for all characters. -/
theorem textbookGRH_of_slitZeroFree
    (h : GeneralizedCompletedPairSlitThetaCriticalZeroFree) :
    TextbookGeneralizedRiemannHypothesis :=
  GRH_IMPLIES_TEXTBOOK_GENERALIZED_RIEMANN_HYPOTHESIS
    (GENERALIZED_COMPLETED_PAIR_SLIT_THETA_CRITICAL_ZERO_FREE_IFF_GRH.1 h)

end NativeGRHHVR
