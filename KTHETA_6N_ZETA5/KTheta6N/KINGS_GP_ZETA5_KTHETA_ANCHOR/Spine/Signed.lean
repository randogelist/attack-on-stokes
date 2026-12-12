import KTheta6N.KINGS_GP_ZETA5_KTHETA_ANCHOR.Spine.Rank
import Mathlib.Tactic.Linarith

/-!
BX25. Finite sign and ordering consequences of the principal-minor and
compound hypotheses in §25. Eigenvalue indices start at zero as in Rank.
The hypotheses retain the matrix expansions and the Perron inequalities.
-/
open Filter
namespace KThetaAnchor.Signed
open KThetaAnchor.Rank
noncomputable section

/-- Order j includes the normalization sign of the original pencil. -/
def signature (n j : ℕ) : ℝ :=
  (-1 : ℝ) ^ ((3*n-3)*j + j*(j-1)/2)

theorem signature_succ (n j : ℕ) :
    signature n (j+1) = signature n j * polarity j n := by
  have ht : (j+1)*(j+1-1) = j*(j-1) + j*2 := by
    cases j with
    | zero => rfl
    | succ k =>
      simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
      ring
  have h : (3*n-3)*(j+1) + (j+1)*(j+1-1)/2 =
      ((3*n-3)*j + j*(j-1)/2) + (3*n-3+j) := by
    rw [ht, Nat.mul_add, Nat.mul_one]
    omega
  unfold signature polarity
  rw [h, pow_add]

/-- Equation (48) from the sum of principal minors of K. The positive
scalar c includes the factorial, determinant and normalization. -/
theorem taylor_sign {ι : Type*} (n j : ℕ) {S : Finset ι}
    (hne : S.Nonempty) (M : ι → ℝ)
    (hM : ∀ i ∈ S, 0 < (-1 : ℝ)^(j*(j-1)/2) * M i)
    {c deriv : ℝ} (hc : 0 < c)
    (hexp : deriv = c * ((-1 : ℝ)^((3*n-3)*j) * ∑ i ∈ S, M i)) :
    0 < signature n j * deriv ∧ deriv ≠ 0 := by
  have hs : 0 < (-1 : ℝ)^(j*(j-1)/2) * ∑ i ∈ S, M i := by
    rw [Finset.mul_sum]
    exact Finset.sum_pos hM hne
  have hp : 0 < ((-1 : ℝ)^((3*n-3)*j))^2 :=
    sq_pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have hd : 0 < signature n j * deriv := by
    rw [hexp, signature, pow_add]
    exact (mul_pos hp (mul_pos hc hs)).trans_eq (by ring)
  exact ⟨hd, fun h => (ne_of_gt hd) (by rw [h, mul_zero])⟩

/-- The order-j exterior product in the original eigenvalue convention. -/
def leading (v : ℕ → ℝ) (j : ℕ) : ℝ := ∏ k ∈ Finset.range j, v k

theorem orientation {n i : ℕ} {v : ℕ → ℝ}
    (hi : 0 < signature n i * leading v i)
    (hs : 0 < signature n (i+1) * leading v (i+1)) :
    0 < polarity i n * v i := by
  refine pos_of_mul_pos_right ?_ hi.le
  rw [signature_succ, leading, Finset.prod_range_succ] at hs
  unfold leading
  exact hs.trans_eq (by ring)

/-- These signed compound hypotheses supply the orientation field in
Rank.Inputs, allowing arbitrary early padding at each fixed rank. -/
theorem eventual_orientation (eig : ℕ → ℕ → ℝ)
    (h : ∀ j, ∀ᶠ n in atTop, 0 < signature n j * leading (fun k => eig k n) j)
    (i : ℕ) : ∀ᶠ n in atTop, 0 < polarity i n * eig i n := by
  filter_upwards [h i, h (i+1)] with n hi hs
  exact orientation (v := fun k => eig k n) hi hs

/-- Compare the leading product with the product replacing its last
index by the next one. This is the specific compound gap used here. -/
theorem strict_modulus {v : ℕ → ℝ} {i : ℕ}
    (h : |leading v i * v (i+1)| < |leading v (i+1)|) :
    |v (i+1)| < |v i| := by
  unfold leading at h
  rw [Finset.prod_range_succ, abs_mul, abs_mul] at h
  by_contra! hle
  exact h.not_ge (mul_le_mul_of_nonneg_left hle (abs_nonneg _))

/-- The root has the opposite sign relative to the center. -/
theorem root_side {n i : ℕ} {u β χ : ℝ}
    (hu : 0 < polarity i n * u) (hχ : χ = β - 1/u) :
    0 < -polarity i n * (χ - β) := by
  have hd : 0 < polarity i n / u := div_pos_iff.mpr (mul_pos_iff.mp hu)
  rw [hχ]
  exact hd.trans_eq (by ring)

/-- Reciprocation turns strict dominance in modulus into strict radial
ordering, so the two roots cannot coincide. -/
theorem strict_distance {u v β χ ψ : ℝ}
    (hv : 0 < |v|) (h : |v| < |u|) (hχ : χ = β - 1/u) (hψ : ψ = β - 1/v) :
    |χ - β| < |ψ - β| ∧ χ ≠ ψ := by
  have hd : |χ - β| < |ψ - β| := by
    rw [show χ - β = -(1/u) by rw [hχ]; ring, show ψ - β = -(1/v) by rw [hψ]; ring,
      abs_neg, abs_neg, abs_div, abs_div, abs_one]
    exact one_div_lt_one_div_of_lt hv h
  exact ⟨hd, fun he => hd.ne (by rw [he])⟩

theorem nearest_odd (k : ℕ) {u β χ : ℝ}
    (hu : 0 < polarity 0 (2*k+1) * u) (hχ : χ = β - 1/u) : χ < β := by
  have hs := root_side hu hχ
  unfold polarity at hs
  rw [show 3*(2*k+1)-3+0 = 2*(3*k) by omega, pow_mul] at hs
  norm_num at hs
  linarith

theorem nearest_even (k : ℕ) {u β χ : ℝ}
    (hu : 0 < polarity 0 (2*k+2) * u) (hχ : χ = β - 1/u) : β < χ := by
  have hs := root_side hu hχ
  unfold polarity at hs
  rw [show 3*(2*k+2)-3+0 = 2*(3*k+1)+1 by omega, pow_succ, pow_mul] at hs
  norm_num at hs
  linarith

end
end KThetaAnchor.Signed
