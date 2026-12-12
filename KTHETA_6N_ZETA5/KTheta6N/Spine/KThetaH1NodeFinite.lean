import KTheta6N.Spine.EnergyBlockExpansion
import KTheta6N.Spine.KThetaH1ActualBlocks

/-!
Internal candidate: finite assembly for the node-block lower bound.
No Lean compiler has been invoked. The one-circle analytic estimates and
one finite ordered-sum identity remain explicit premises; this is not H1.
-/

open Finset
open scoped BigOperators
namespace KTheta.H1NodeFinite
noncomputable section

/-- For a symmetric function with zero diagonal, the ordered sum is twice
the strictly upper-triangular sum. This is finite arithmetic only. -/
theorem sum_symmetric_zero_diagonal (m : ℕ) (f : Fin m → Fin m → ℝ)
    (hsym : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    (∑ i : Fin m, ∑ j : Fin m, f i j) =
      2 * (∑ i : Fin m, ∑ j ∈ Ioi i, f i j) := by
  classical
  have hpartition (i j : Fin m) :
      f i j = (if i < j then f i j else 0) +
        (if j < i then f i j else 0) := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [hij, not_lt_of_ge (le_of_lt hij)]
    · subst j
      simp [hdiag]
    · simp [hij, not_lt_of_ge (le_of_lt hij)]
  have htranspose :
      (∑ i : Fin m, ∑ j : Fin m, if j < i then f i j else 0) =
        ∑ i : Fin m, ∑ j : Fin m, if i < j then f i j else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hsym j i]
  have hupper :
      (∑ i : Fin m, ∑ j : Fin m, if i < j then f i j else 0) =
        ∑ i : Fin m, ∑ j ∈ Ioi i, f i j := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  calc
    (∑ i : Fin m, ∑ j : Fin m, f i j) =
        ∑ i : Fin m, ∑ j : Fin m,
          ((if i < j then f i j else 0) +
            (if j < i then f i j else 0)) := by
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_congr rfl
      intro j hj
      exact hpartition i j
    _ =
        (∑ i : Fin m, ∑ j : Fin m, if i < j then f i j else 0) +
          (∑ i : Fin m, ∑ j : Fin m, if j < i then f i j else 0) := by
      simp only [Finset.sum_add_distrib]
    _ = 2 * (∑ i : Fin m, ∑ j ∈ Ioi i, f i j) := by
      rw [htranspose, hupper]
      ring

/-- Expand the logarithm of the nonzero Vandermonde determinant into its
strictly upper-triangular logarithmic differences. -/
theorem log_det_vandermonde_upper (m : ℕ) (z : Fin m → ℝ)
    (hd : (Matrix.vandermonde z).det ≠ 0) :
    Real.log (Matrix.vandermonde z).det =
      ∑ i : Fin m, ∑ j ∈ Ioi i, Real.log (z j - z i) := by
  classical
  have houter (i : Fin m) : (∏ j ∈ Ioi i, (z j - z i)) ≠ 0 := by
    intro h
    apply hd
    rw [Matrix.det_vandermonde]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h
  have hfactor (i j : Fin m) (hj : j ∈ Ioi i) : z j - z i ≠ 0 := by
    intro h
    apply houter i
    exact Finset.prod_eq_zero hj h
  rw [Matrix.det_vandermonde, Real.log_prod (fun i _ => houter i)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Real.log_prod (fun j hj => hfactor i j hj)]

/-- Ordered off-diagonal logarithms count each Vandermonde factor twice.
The determinant nonzero assumption justifies the log-of-product step. -/
theorem vandermonde_ordered_log_sum (m : ℕ) (z : Fin m → ℝ)
    (hd : (Matrix.vandermonde z).det ≠ 0) :
    (∑ i : Fin m, ∑ j : Fin m,
      if i = j then 0 else Real.log (z j - z i)) =
      2 * Real.log (Matrix.vandermonde z).det := by
  classical
  let f : Fin m → Fin m → ℝ := fun i j =>
    if i = j then 0 else Real.log (z j - z i)
  have hsym : ∀ i j, f i j = f j i := by
    intro i j
    by_cases hij : i = j
    · subst j
      simp [f]
    · have hlog : Real.log (z i - z j) = Real.log (z j - z i) := by
        have heq : z i - z j = -(z j - z i) := by ring
        rw [heq, Real.log_neg_eq_log]
      simp [f, hij, Ne.symm hij, hlog]
  have hdiag : ∀ i, f i i = 0 := by intro i; simp [f]
  have hupper : (∑ i : Fin m, ∑ j ∈ Ioi i, f i j) =
      ∑ i : Fin m, ∑ j ∈ Ioi i, Real.log (z j - z i) := by
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
    simp [f, hij]
  have hs := sum_symmetric_zero_diagonal m f hsym hdiag
  rw [hupper, ← log_det_vandermonde_upper m z hd] at hs
  exact hs

/-- Pairwise Jensen bounds imply an ordered finite-sum bound. The separate
`hordered` premise is the exact finite Vandermonde log-product identity. -/
theorem double_sum_of_pairwise_bounds (m : ℕ) (z : Fin m → ℝ)
    (J : Fin m → Fin m → ℝ) (rho : ℝ)
    (hdiag : ∀ i, Real.log rho ≤ J i i)
    (hoff : ∀ i j, i ≠ j → Real.log (z j - z i) ≤ J i j)
    (hordered : (∑ i : Fin m, ∑ j : Fin m,
      if i = j then 0 else Real.log (z j - z i)) =
      2 * Real.log (Matrix.vandermonde z).det) :
    (m : ℝ) * Real.log rho + 2 * Real.log (Matrix.vandermonde z).det ≤
      ∑ i : Fin m, ∑ j : Fin m, J i j := by
  classical
  have hpoint (i j : Fin m) :
      (if i = j then Real.log rho else Real.log (z j - z i)) ≤ J i j := by
    by_cases h : i = j
    · subst j
      simpa using hdiag i
    · simpa [h] using hoff i j h
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) =>
    Finset.sum_le_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin m))) => hpoint i j
  have hsplit (i j : Fin m) :
      (if i = j then Real.log rho else Real.log (z j - z i)) =
      (if i = j then Real.log rho else 0) +
        (if i = j then 0 else Real.log (z j - z i)) := by
    split_ifs <;> simp_all
  simp_rw [hsplit, Finset.sum_add_distrib] at hsum
  have hdiagsum : (∑ i : Fin m, ∑ j : Fin m,
      if i = j then Real.log rho else 0) = (m : ℝ)*Real.log rho := by
    simp
  rw [hdiagsum, hordered] at hsum
  exact hsum

/-- With the scalar pair-integral estimate separated, a nonnegative weight
cancels against the frozen K² factor. This requires n>0. -/
theorem nodeBlock_scalar_normalization (n : ℕ) (hn : 0 < n)
    (x : Fin (6*n) → ℝ) (eps : ℝ) :
    64*(n:ℝ)^2 * SecondEnergy.nodeBlock n x eps =
      ∑ i : Fin (6*n), ∑ j : Fin (6*n),
        FirstEnergy.probabilityPairInt (MoEnergyAmend.atomCurve n x eps)
          SecondEnergy.logKernel (Sum.inl i) (Sum.inl j) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  unfold SecondEnergy.nodeBlock
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [hnR]
  <;> ring

/-- Finite assembly of the exact frozen node lower estimate. The remaining
inputs are the diagonal and off-diagonal one-circle bounds for the actual
normalized pair integrals. Their analytic proofs are not asserted here. -/
theorem node_lower_of_pairwise_circle_bounds (n : ℕ) (hn : 0 < n)
    (x : Fin (6*n) → ℝ)
    (hd : (Matrix.vandermonde (fun i => (x i)^2)).det ≠ 0)
    (hdiag : ∀ i : Fin (6*n), Real.log (H1ActualBlocks.radius n) ≤
      FirstEnergy.probabilityPairInt
        (MoEnergyAmend.atomCurve n x (H1ActualBlocks.radius n))
        SecondEnergy.logKernel (Sum.inl i) (Sum.inl i))
    (hoff : ∀ i j : Fin (6*n), i ≠ j → Real.log ((x j)^2 - (x i)^2) ≤
      FirstEnergy.probabilityPairInt
        (MoEnergyAmend.atomCurve n x (H1ActualBlocks.radius n))
        SecondEnergy.logKernel (Sum.inl i) (Sum.inl j)) :
    2 * Real.log (Matrix.vandermonde (fun i => (x i)^2)).det -
        12*(n:ℝ)*Real.log (8*(n:ℝ)) ≤
      64*(n:ℝ)^2 * SecondEnergy.nodeBlock n x (H1ActualBlocks.radius n) := by
  let z : Fin (6*n) → ℝ := fun i => (x i)^2
  let J : Fin (6*n) → Fin (6*n) → ℝ := fun i j =>
    FirstEnergy.probabilityPairInt
      (MoEnergyAmend.atomCurve n x (H1ActualBlocks.radius n))
      SecondEnergy.logKernel (Sum.inl i) (Sum.inl j)
  have hbound := double_sum_of_pairwise_bounds (6*n) z J
    (H1ActualBlocks.radius n) hdiag hoff (vandermonde_ordered_log_sum (6*n) z hd)
  have hlogrho : Real.log (H1ActualBlocks.radius n) =
      -2 * Real.log (8*(n:ℝ)) := by
    unfold H1ActualBlocks.radius
    rw [Real.log_inv, Real.log_pow]
    norm_num
  simp only [Nat.cast_mul, Nat.cast_ofNat, hlogrho] at hbound
  rw [nodeBlock_scalar_normalization n hn x (H1ActualBlocks.radius n)]
  dsimp only [z, J] at hbound
  nlinarith only [hbound]

end
end KTheta.H1NodeFinite
