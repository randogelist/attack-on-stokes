import KTheta6N.Spine.NextMiddle

/-!
# Constructed monic bases for the middle-prime route

Candidate for the user's native Lean toolchain; not compiled locally.  This
builds the coefficient basis out of prescribed square-class multiplicities
and supplies its degree and determinant facts to the audited root-cutoff
bridge.  It does not prove that the multiplicities can be allocated with the
needed root counts, degree budget, or deficit estimate.
-/

open Polynomial Finset
open scoped BigOperators

noncomputable section
namespace KTheta.Phase2Middle

/-- Sum a finite arithmetic progression of putative deficits.  The class
scale is kept symbolic, so both ordinary classes (e = 1) and the zero class
(e = 2) use the same identity. -/
theorem progression_sum (d e : ℤ) (q : ℕ) :
    (∑ l ∈ Finset.range q, (d - 2*e*(l : ℤ))) =
      (q : ℤ)*d - e*(q : ℤ)*((q : ℤ)-1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- If every selected slot lies below the cutoff, the sum of its positive
parts is the exact quadratic expression used by the profile.  Establishing
that the frozen slot count satisfies this hypothesis is a separate task. -/
theorem selected_deficit_sum (d e : ℤ) (q : ℕ)
    (hslot : ∀ l ∈ Finset.range q, 0 ≤ d - 2*e*(l : ℤ)) :
    (∑ l ∈ Finset.range q, max 0 (d - 2*e*(l : ℤ))) =
      (q : ℤ)*d - e*(q : ℤ)*((q : ℤ)-1) := by
  calc
    _ = ∑ l ∈ Finset.range q, (d - 2*e*(l : ℤ)) := by
      apply Finset.sum_congr rfl
      intro l hl
      exact max_eq_right (hslot l hl)
    _ = _ := progression_sum d e q

/-- A finite product of the factors for the square classes selected in `s`. -/
def pack (s : Finset ℕ) (m : ℕ → ℕ) : ℚ[X] :=
  ∏ c ∈ s, (X + C ((c : ℚ)^2)) ^ m c

theorem pack_monic (s : Finset ℕ) (m : ℕ → ℕ) : (pack s m).Monic := by
  unfold pack
  exact Polynomial.monic_prod_of_monic s _ (fun c _ => (monic_X_add_C _).pow _)

theorem pack_natDegree (s : Finset ℕ) (m : ℕ → ℕ) :
    (pack s m).natDegree = ∑ c ∈ s, m c := by
  unfold pack
  rw [Polynomial.natDegree_prod_of_monic s _ (fun c _ => (monic_X_add_C _).pow _)]
  simp only [Polynomial.natDegree_pow_X_add_C]

/-- Pad the prescribed class factors with powers of X to degree `i`. -/
def row (s : Finset ℕ) (m : ℕ → ℕ) (i : ℕ) : ℚ[X] :=
  X ^ (i - ∑ c ∈ s, m c) * pack s m

theorem row_monic (s : Finset ℕ) (m : ℕ → ℕ) (i : ℕ) :
    (row s m i).Monic :=
  (monic_X.pow _).mul (pack_monic s m)

theorem row_natDegree (s : Finset ℕ) (m : ℕ → ℕ) (i : ℕ)
    (hm : ∑ c ∈ s, m c ≤ i) : (row s m i).natDegree = i := by
  unfold row
  rw [(monic_X.pow _).natDegree_mul (pack_monic s m),
    Polynomial.natDegree_X_pow, pack_natDegree]
  omega

/-- Any family of monic polynomials of successive degrees has determinant one
in the coefficient convention used by `NormMiddle`. -/
theorem monic_coefficient_det (h : ℕ) (E : Fin h → ℚ[X])
    (hm : ∀ j, (E j).Monic)
    (hd : ∀ j, (E j).natDegree = j.val) :
    (NormMiddle.coeffMatrix E).det = 1 := by
  let A : Matrix (Fin h) (Fin h) ℚ := (NormMiddle.coeffMatrix E).transpose
  have ht : A.IsUpperTriangular := by
    intro i j hji
    change (E j).coeff i.val = 0
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    rw [hd j]
    exact hji
  have hA : A.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    apply Finset.prod_eq_one
    intro i _
    change (E i).coeff i.val = 1
    have hc : (E i).coeff (E i).natDegree = 1 := by
      rw [Polynomial.coeff_natDegree]
      exact hm i
    simpa only [hd i] using hc
  simpa only [A, Matrix.det_transpose] using hA

/-- The concrete row family is automatically a determinant-one basis when
all prescribed multiplicities fit within the corresponding row degree. -/
theorem row_basis (h : ℕ) (s : Finset ℕ) (m : Fin h → ℕ → ℕ)
    (hm : ∀ j, ∑ c ∈ s, m j c ≤ j.val) :
    (∀ j : Fin h, (row s (m j) j.val).natDegree < h) ∧
    (NormMiddle.coeffMatrix (fun j : Fin h => row s (m j) j.val)).det = 1 := by
  constructor
  · intro j
    rw [row_natDegree s (m j) j.val (hm j)]
    exact j.isLt
  · apply monic_coefficient_det
    · intro j
      exact row_monic s (m j) j.val
    · intro j
      exact row_natDegree s (m j) j.val (hm j)

/-- Middle-prime valuation with the basis made explicit.  The root multiset,
root-count lower bounds, the multiplicity budget and the deficit estimate are
still genuine hypotheses; this theorem does not claim to construct them. -/
theorem F_GV_of_constructed_rows (n p : ℕ) [Fact p.Prime]
    (hn : Normalization.Profile.localThreshold ≤ n) (hsmall : n < 108*p)
    (s : Finset ℕ) (m : Fin (6*n) → ℕ → ℕ)
    (hm : ∀ j, ∑ c ∈ s, m j c ≤ j.val)
    (t : Fin (6*n) → ℚ)
    (M : Fin (6*n) → Fin (6*n) → Multiset ℤ)
    (hM : ∀ a b, Apery.tpol (M a b) =
      Family.D n ^ 5 * row s (m a) a.val * row s (m b) b.val)
    (hcard : ∀ a b, (M a b).card ≤ 17*n)
    (hβ : ∀ a b (c : ZMod p), (t a+t b)/2 ≤
      ((if c = 0 then 5 else 0) +
        ((M a b).filter fun γ : ℤ => (γ : ZMod p) = c).card +
        ((M a b).filter fun γ : ℤ => (γ : ZMod p) = -c).card : ℕ) -
      (Apery.plc p (Apery.PlK (8*n)) c).card)
    (hdeficit : ∑ a, max 0 ((Normalization.Profile.middleLevel n p : ℚ) - t a) ≤
      ((∑ c ∈ Finset.range (p/2+1),
        Normalization.Profile.middleDeficit n p c : ℤ) : ℚ)) :
    Apery.GV p (Family.F n) (Normalization.Profile.Lmiddle n p : ℚ) := by
  have hb := row_basis (6*n) s m hm
  exact NextMiddle.F_GV_of_root_cutoff n p hn hsmall
    (fun j => row s (m j) j.val) hb.1 hb.2 t M hM hcard hβ hdeficit

end KTheta.Phase2Middle
end
