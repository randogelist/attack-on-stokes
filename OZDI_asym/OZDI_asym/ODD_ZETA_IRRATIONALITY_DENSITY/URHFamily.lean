import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBridge

/-!
# The family step

The theorem takes the object type and marked-zero predicate directly.
Its conclusion is the unfolded UNIVERSAL_RH_PLUS for that fixed family.
The primitive Dirichlet specialization supplies reflection from the
functional equation, without an extra coverage assumption.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

theorem reflected_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hp : χ.IsPrimitive) {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : χ.LFunction s = 0) : (χ⁻¹).LFunction (1 - s) = 0 := by
  have hn : s ≠ 0 := by intro e; simp [e] at h0
  have hr : 1 - s ≠ 0 := sub_ne_zero.mpr (by intro e; simp [← e] at h1)
  have hg : χ.gammaFactor s ≠ 0 := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def]
      exact Complex.Gammaℝ_ne_zero_of_re_pos h0
    · rw [ho.gammaFactor_def]
      apply Complex.Gammaℝ_ne_zero_of_re_pos
      rw [Complex.add_re, Complex.one_re]
      linarith
  rw [χ.LFunction_eq_completed_div_gammaFactor s (Or.inl hn)] at hz
  have hc := (div_eq_zero_iff.mp hz).resolve_right hg
  have hi : (χ⁻¹).IsPrimitive := by
    rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
    exact hp
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor _ _ (Or.inl hr),
    hi.completedLFunction_one_sub, inv_inv, hc, mul_zero, zero_div]

/-- The conclusion is the literal PrimitiveDirichletGRH proposition. -/
theorem primitive_grh_of_quarter
    (hq : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → Quarter (samples χ.LFunction)) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
      χ.IsPrimitive → ∀ s : ℂ, 0 < s.re → s.re < 1 →
        χ.LFunction s = 0 → s.re = (1:ℝ)/2 := by
  intro N _ χ hp s h0 h1 hz
  rcases lt_trichotomy s.re (1/2) with hl | he | hr
  · have hi : (χ⁻¹).IsPrimitive := by
      rw [DirichletCharacter.IsPrimitive, DirichletCharacter.conductor_inv]
      exact hp
    have hh : 1/2 < (1-s).re := by rw [Complex.sub_re, Complex.one_re]; linarith
    have hn : 1-s ≠ 1 := by intro e; simp at e; simp [e] at h0
    exact (dirichlet_right χ⁻¹ (hq N _ hi) hh hn (reflected_zero hp h0 h1 hz)).elim
  · exact he
  · exact (dirichlet_right χ (hq N _ hp) hr (by intro e; simp [e] at h1) hz).elim

/-- Two-sided realization is imposed only on marked zeros. The reflected
zero can belong to a different object, as for a nonreal character. -/
theorem universal_of_quarter {ι : Type} (marked : ι → ℂ → Prop)
    {A : Type} (F : A → ℂ → ℂ)
    (hi : ∀ a, HasInverseSeries (F a))
    (hn : ∀ a (s : ℂ), 1 < s.re → F a s ≠ 0)
    (hd : ∀ a (s : ℂ), 1/2 < s.re → s ≠ 1 → DifferentiableAt ℂ (F a) s)
    (cover : ∀ i s, marked i s → ∃ a b t,
      s ≠ 1 ∧ t ≠ 1 ∧ F a s = 0 ∧ F b t = 0 ∧ t.re = 1 - s.re)
    (hq : ∀ a, Quarter (samples (F a))) :
    ∀ i s, marked i s → s.re = (1:ℝ)/2 := by
  intro i s hs
  obtain ⟨a, b, t, hs1, ht1, ha, hb, he⟩ := cover i s hs
  have bound (j : A) (z : ℂ) (hz : z ≠ 1) (hz' : F j z = 0) : z.re ≤ 1/2 :=
    le_of_not_gt fun h => right_of_quarter (hi j) (hn j) (hd j) (hq j) h hz hz'
  linarith only [bound a s hs1 ha, bound b t ht1 hb, he]

def Weighted (f : ℕ → ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → t < 1/4 → Summable (fun k : ℕ => ((k:ℝ)+1)^t * ‖delta f k‖)

theorem Weighted.quarter {f : ℕ → ℂ} (h : Weighted f) : Quarter f :=
  fun x hx hx' => control_of_weighted h x (lt_of_lt_of_le zero_lt_one hx) hx'

#print axioms reflected_zero
#print axioms primitive_grh_of_quarter
#print axioms universal_of_quarter
#print axioms Weighted.quarter

end Secondgen.Admission.OddURH

end
