import OddZeta.Uniform10r3.Spine.InnerShift
import OddZeta.Uniform10r3.Spine.InnerReflect
import OddZeta.Uniform10r3.Spine.Denominator

/-! A single rational matrix, specified by the coefficients at the genuine poles.
The same integers z s and Q work at every scale. -/
noncomputable section
namespace UniformOddZeta

def ClearedData (r Q : ℕ) (z : ℕ → ℤ) : Prop :=
  ∀ s ∈ Indices r, (Q:ℝ) * OddZeta.zetaR s = (z s:ℝ)

theorem cleared_data {r Q : ℕ} (h : ClearsWindow r Q) : ∃ z, ClearedData r Q z := by
  classical
  have hh : ∀ s, ∃ a : ℤ, s ∈ Indices r → (Q:ℝ) * OddZeta.zetaR s = (a:ℝ) := by
    intro s
    by_cases hs : s ∈ Indices r
    · obtain ⟨a,ha⟩ := h.2 s hs
      exact ⟨a,fun _ => ha⟩
    exact ⟨0,fun h' => (hs h').elim⟩
  choose z hz using hh
  exact ⟨z,hz⟩

def poleMoment (r t e Q : ℕ) (z : ℕ → ℤ) : ℚ :=
  ∑ s ∈ Finset.Icc r (cutoff r - 1), ∑ p ∈ innerField t,
    innerDerived r t (innerCoeff r t e) s p * ((z s:ℚ) - Q * harmonic s p)

private theorem cleared_row (Q s : ℕ) (z : ℕ → ℤ) (P : Finset ℕ) (b : ℕ → ℚ)
    (h : (Q:ℝ) * OddZeta.zetaR s = (z s:ℝ) ∨ ∑ p ∈ P, b p = 0) :
    (Q:ℝ) * (((∑ p ∈ P, b p : ℚ):ℝ) * OddZeta.zetaR s -
      ((∑ p ∈ P, b p * harmonic s p : ℚ):ℝ)) =
    ((∑ p ∈ P, b p * ((z s:ℚ) - Q * harmonic s p) : ℚ) : ℝ) := by
  have ha : (∑ p ∈ P, b p * ((z s:ℚ) - Q * harmonic s p)) =
      (∑ p ∈ P, b p) * (z s:ℚ) - Q * (∑ p ∈ P, b p * harmonic s p) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    ring
  rw [ha, Rat.cast_sub, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast]
  rcases h with hz|hh
  · rw [← hz]; ring
  · rw [hh, Rat.cast_zero]; ring

theorem pole_moment_eq (r t e Q : ℕ) (z : ℕ → ℤ) (hr : Odd r) (h3 : 3 ≤ r)
    (he : e ≤ 2 * halfDegree r t) (hz : ClearedData r Q z) :
    (poleMoment r t e Q z : ℝ) = (Q:ℝ) * moment r t e := by
  obtain ⟨_,hs,van,hd⟩ := inner_identity_explicit r t e hr h3 he
  let c := innerDerived r t (innerCoeff r t e)
  let S := Finset.Icc r (cutoff r - 1)
  have ht : HasSum (fun m : ℕ => ∑ s ∈ S, ∑ p ∈ innerField t,
      (c s p : ℝ) * reciprocal s (m+p))
      (∑ s ∈ S, (((∑ p ∈ innerField t, c s p : ℚ) : ℝ) * OddZeta.zetaR s -
        ((∑ p ∈ innerField t, c s p * harmonic s p : ℚ) : ℝ))) :=
    hasSum_sum fun s hS => sum_poles s (hs s hS) (innerField t) (c s)
  have hu : innerTerm r t e = fun m => ∑ s ∈ S, ∑ p ∈ innerField t,
      (c s p : ℝ) * reciprocal s (m+p) := funext hd
  rw [← hu] at ht
  rw [(inner_sum r t e hr h3 he).unique ht, Finset.mul_sum, poleMoment, Rat.cast_sum]
  refine Finset.sum_congr rfl fun s hS => ?_
  symm
  apply cleared_row Q s z (innerField t) (c s)
  by_cases h : s ∈ Indices r
  · exact Or.inl (hz s h)
  exact Or.inr (van s hS h)

def poleMatrix (r t Q : ℕ) (z : ℕ → ℤ) (I J : Pick r t) :
    Matrix (Fin (size r t)) (Fin (size r t)) ℚ :=
  Matrix.of fun i j => poleMoment r t ((I i).val+(J j).val) Q z

theorem pole_det (r t Q : ℕ) (z : ℕ → ℤ) (I J : Pick r t)
    (hr : Odd r) (h3 : 3 ≤ r) (hz : ClearedData r Q z) :
    ((poleMatrix r t Q z I J).det : ℝ) = (Q:ℝ) ^ size r t * delta r t I J := by
  have he : (Rat.castHom ℝ).mapMatrix (poleMatrix r t Q z I J) =
      (Q:ℝ) • block r t I J := by
    ext i j
    have hi := (I i).isLt
    have hj := (J j).isLt
    exact pole_moment_eq r t ((I i).val+(J j).val) Q z hr h3 (by omega) hz
  change (Rat.castHom ℝ) (poleMatrix r t Q z I J).det = _
  rw [RingHom.map_det, he, Matrix.det_smul, Fintype.card_fin, delta]

#print axioms UniformOddZeta.pole_det
end UniformOddZeta
