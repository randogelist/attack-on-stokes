import OddZeta.Uniform10r3.Spine.Hankel

/-! Clearing the complete symmetric denominator of the monomial weight. -/
noncomputable section

namespace UniformOddZeta

open scoped BigOperators

/-- Numerator over the full denominator with multiplicity cutoff r - r
at every integer in the interval from -M t to M t. -/
def numerator (r t e : ℕ) : Polynomial ℚ :=
  Polynomial.X ^ (2 * e + 1) *
    (∏ j ∈ Finset.Ico (poleEnd t) (M t),
      (Polynomial.X - Polynomial.C (↑(j + 1 : ℕ) : ℚ)) *
        (Polynomial.X + Polynomial.C (↑(j + 1 : ℕ) : ℚ))) ^ cutoff r

theorem numerator_degree (r t e : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (he : e ≤ 2 * halfDegree r t) :
    (numerator r t e).natDegree + 1 < (2 * M t + 1) * (cutoff r - r) := by
  let f : ℕ → Polynomial ℚ := fun j =>
    (Polynomial.X - Polynomial.C (↑(j + 1 : ℕ) : ℚ)) *
      (Polynomial.X + Polynomial.C (↑(j + 1 : ℕ) : ℚ))
  have hpair (j : ℕ) : (f j).natDegree ≤ 2 := by
    unfold f
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_add_C] <;> omega
  have hprod :
      (∏ j ∈ Finset.Ico (poleEnd t) (M t), f j).natDegree ≤
        (M t - poleEnd t) * 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.Ico (poleEnd t) (M t), (f j).natDegree :=
        Polynomial.natDegree_prod_le _ f
      _ ≤ ∑ _j ∈ Finset.Ico (poleEnd t) (M t), (2 : ℕ) :=
        Finset.sum_le_sum fun j _ => hpair j
      _ = _ := by simp [Nat.card_Ico]
  have hx : ((Polynomial.X : Polynomial ℚ) ^ (2 * e + 1)).natDegree ≤ 2 * e + 1 := by
    refine Polynomial.natDegree_pow_le.trans ?_
    simp
  have hnum : (numerator r t e).natDegree ≤
      2 * e + 1 + cutoff r * ((M t - poleEnd t) * 2) := by
    exact Polynomial.natDegree_mul_le_of_le hx
      (Polynomial.natDegree_pow_le_of_le (cutoff r) hprod)
  obtain ⟨_, _, hcut, _, _⟩ := cutoff_spec r hr h3
  have heq : 4 * halfDegree r t + cutoff r * ((M t - poleEnd t) * 2) =
      2 * M t * (cutoff r - r) := by
    have hu : 4 * (7 * cutoff r - 10 * r) + 12 * cutoff r =
        40 * (cutoff r - r) := by omega
    rw [show M t - poleEnd t = 6 * t by unfold M poleEnd; omega]
    unfold M halfDegree
    calc
      _ = (4 * (7 * cutoff r - 10 * r) + 12 * cutoff r) * t := by ring
      _ = _ := by rw [hu]; ring
  rw [add_mul, one_mul, ← heq]
  omega

theorem numerator_eval (r t e : ℕ) (x : ℝ) :
    (numerator r t e).eval₂ (Rat.castHom ℝ) x =
      x ^ (2 * e + 1) *
        (∏ j ∈ Finset.Ico (poleEnd t) (M t),
          (x - (↑(j + 1 : ℕ) : ℝ)) * (x + (↑(j + 1 : ℕ) : ℝ))) ^ cutoff r := by
  let f := Polynomial.eval₂RingHom (Rat.castHom ℝ) x
  have hx : f Polynomial.X = x := by
    change Polynomial.eval₂ (Rat.castHom ℝ) x Polynomial.X = x
    rw [Polynomial.eval₂_X]
  have hc (j : ℕ) : f (Polynomial.C (j : ℚ)) = (j : ℝ) := by
    change Polynomial.eval₂ (Rat.castHom ℝ) x (Polynomial.C (j : ℚ)) = (j : ℝ)
    rw [Polynomial.eval₂_C]
    exact map_natCast (Rat.castHom ℝ) j
  change f (numerator r t e) = _
  simp only [numerator, map_mul, map_pow, map_prod, map_add, map_sub, hx, hc]

end UniformOddZeta
