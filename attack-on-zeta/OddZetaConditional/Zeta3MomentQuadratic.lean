import OddZetaConditional.Zeta3AnnihilatorExistence
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Exact real quadratic forms for the zeta-three determinant

This module transports the canonical rational annihilator to the reals,
proves its moment-kernel shift, and completes the quadratic form about it.
Adjacent differences identify the zero-sum remainder with the already
positive cube-difference matrix. The canonical annihilator is therefore
the unique minimum on the affine hyperplane of vectors with sum one.

All arguments are finite. No actual moment-series enclosure, cofinal
arithmetic certificate, or irrationality conclusion is supplied here.

PREPARED_SOURCE: static inspection only. No native acceptance or
certification is claimed for this new module.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.Zeta3MomentQuadratic

open scoped BigOperators Matrix

/-- The existing rational determinant root, viewed in the reals. -/
def root (n : ℕ) : ℝ := (determinantRoot 3 n : ℝ)

/-- The existing canonical rational annihilator, viewed in the reals. -/
def coefficients (n : ℕ) : Fin (n + 1) → ℝ :=
  fun i => (Zeta3AnnihilatorExistence.coefficients n i : ℝ)

/-- The real moment matrix, with exactly the original harmonic indices. -/
def momentMatrix (n : ℕ) (X : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j => X - (harmonic 3 (i.val + j.val) : ℝ)

/-- The finite real quadratic form of the moment matrix. -/
def energy {n : ℕ} (X : ℝ) (u : Fin (n + 1) → ℝ) : ℝ :=
  u ⬝ᵥ ((momentMatrix n X) *ᵥ u)

theorem coefficients_sum (n : ℕ) : (∑ i, coefficients n i) = 1 := by
  have h := (Zeta3AnnihilatorExistence.coefficients_spec n).normalized
  change (∑ i, (Zeta3AnnihilatorExistence.coefficients n i : ℝ)) = 1
  exact_mod_cast h

theorem coefficients_annihilate (n j : ℕ) (hj : j < n) :
    (∑ i, coefficients n i / (((i.val + j + 1 : ℕ) : ℝ) ^ 3)) = 0 := by
  have h := (Zeta3AnnihilatorExistence.coefficients_spec n).annihilates j hj
  change (∑ i, (Zeta3AnnihilatorExistence.coefficients n i : ℝ) /
    (((i.val + j + 1 : ℕ) : ℝ) ^ 3)) = 0
  exact_mod_cast h

/-- All shifted harmonic readouts give the same existing root. -/
theorem coefficients_harmonic_sum (n j : ℕ) (hj : j ≤ n) :
    (∑ i, coefficients n i * (harmonic 3 (i.val + j) : ℝ)) = root n := by
  have h := Zeta3ReciprocalCubes.shifted_harmonic_sum
    (Zeta3AnnihilatorExistence.coefficients n)
    (Zeta3AnnihilatorExistence.coefficients_spec n) j hj
  rw [Zeta3AnnihilatorExistence.coefficients_candidate_eq_root] at h
  change (∑ i, (Zeta3AnnihilatorExistence.coefficients n i : ℝ) *
    (harmonic 3 (i.val + j) : ℝ)) = (determinantRoot 3 n : ℝ)
  exact_mod_cast h

theorem coefficients_ne_zero (n : ℕ) : coefficients n ≠ 0 := by
  intro h
  have hs := coefficients_sum n
  simp [h] at hs

theorem momentMatrix_transpose (n : ℕ) (X : ℝ) :
    (momentMatrix n X)ᵀ = momentMatrix n X := by
  ext i j
  simp [momentMatrix, Matrix.transpose_apply, Nat.add_comm]

/-- A row of the real moment product, separated into its affine part. -/
theorem momentMatrix_mulVec_apply {n : ℕ} (X : ℝ)
    (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ((momentMatrix n X) *ᵥ u) j =
      X * (∑ i, u i) - ∑ i, u i * (harmonic 3 (i.val + j.val) : ℝ) := by
  change (∑ i, (X - (harmonic 3 (j.val + i.val) : ℝ)) * u i) = _
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm j.val i.val, mul_comm]

theorem momentMatrix_mulVec_shift {n : ℕ} (X Y : ℝ)
    (u : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    ((momentMatrix n X) *ᵥ u) j =
      ((momentMatrix n Y) *ᵥ u) j + (X - Y) * (∑ i, u i) := by
  rw [momentMatrix_mulVec_apply, momentMatrix_mulVec_apply]
  ring

/-- Exact real kernel shift of the canonical normalized annihilator. -/
theorem momentMatrix_mulVec_coefficients (n : ℕ) (X : ℝ) :
    (momentMatrix n X) *ᵥ coefficients n = fun _ => X - root n := by
  funext j
  rw [momentMatrix_mulVec_apply, coefficients_sum,
    coefficients_harmonic_sum n j.val (Nat.le_of_lt_succ j.isLt), mul_one]

theorem momentMatrix_root_mulVec_coefficients (n : ℕ) :
    (momentMatrix n (root n)) *ᵥ coefficients n = 0 := by
  rw [momentMatrix_mulVec_coefficients]
  funext i
  simp

theorem energy_coefficients (n : ℕ) (X : ℝ) :
    energy X (coefficients n) = X - root n := by
  unfold energy
  rw [momentMatrix_mulVec_coefficients]
  change (∑ i, coefficients n i * (X - root n)) = X - root n
  rw [← Finset.sum_mul, coefficients_sum, one_mul]

private theorem dotProduct_mulVec_comm {n : ℕ} (X : ℝ)
    (u v : Fin (n + 1) → ℝ) :
    u ⬝ᵥ ((momentMatrix n X) *ᵥ v) =
      v ⬝ᵥ ((momentMatrix n X) *ᵥ u) := by
  have h := Matrix.dotProduct_transpose_mulVec (momentMatrix n X) u v
  rwa [momentMatrix_transpose] at h

private theorem dotProduct_mulVec_coefficients {n : ℕ} (X : ℝ)
    (u : Fin (n + 1) → ℝ) :
    u ⬝ᵥ ((momentMatrix n X) *ᵥ coefficients n) =
      (X - root n) * (∑ i, u i) := by
  rw [momentMatrix_mulVec_coefficients]
  change (∑ i, u i * (X - root n)) = _
  rw [← Finset.sum_mul, mul_comm]

/-- The exact expansion before choosing the normalizing scalar. -/
theorem energy_sub_smul_coefficients {n : ℕ} (X a : ℝ)
    (u : Fin (n + 1) → ℝ) :
    energy X (u - a • coefficients n) =
      energy X u - 2 * a * (X - root n) * (∑ i, u i) +
        a ^ 2 * (X - root n) := by
  have huc := dotProduct_mulVec_coefficients X u
  have hcu : coefficients n ⬝ᵥ ((momentMatrix n X) *ᵥ u) =
      (X - root n) * (∑ i, u i) := by
    rw [dotProduct_mulVec_comm]
    exact huc
  have hcc := energy_coefficients n X
  change coefficients n ⬝ᵥ ((momentMatrix n X) *ᵥ coefficients n) =
    X - root n at hcc
  simp only [energy, Matrix.mulVec_sub, Matrix.mulVec_smul,
    sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_eq_mul]
  rw [huc, hcu, hcc]
  ring

theorem energy_shift {n : ℕ} (X Y : ℝ) (u : Fin (n + 1) → ℝ) :
    energy X u = energy Y u + (X - Y) * (∑ i, u i) ^ 2 := by
  calc
    _ = ∑ i, u i *
        (((momentMatrix n Y) *ᵥ u) i + (X - Y) * (∑ j, u j)) := by
      unfold energy dotProduct
      apply Finset.sum_congr rfl
      intro i _
      rw [momentMatrix_mulVec_shift X Y]
    _ = energy Y u + (∑ i, u i) * ((X - Y) * (∑ j, u j)) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
        energy, dotProduct]
    _ = _ := by ring

theorem energy_zeroSum_eq {n : ℕ} (X Y : ℝ)
    (u : Fin (n + 1) → ℝ) (hu : (∑ i, u i) = 0) :
    energy X u = energy Y u := by
  rw [energy_shift X Y, hu]
  ring

/-- Remove the component along the normalized annihilator. -/
def centered {n : ℕ} (u : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  u - (∑ i, u i) • coefficients n

theorem centered_sum {n : ℕ} (u : Fin (n + 1) → ℝ) :
    (∑ i, centered u i) = 0 := by
  simp only [centered, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_sub_distrib, ← Finset.mul_sum, coefficients_sum,
    mul_one, sub_self]

/-- Exact finite completion; the remainder is independent of X. -/
theorem energy_completion {n : ℕ} (X : ℝ) (u : Fin (n + 1) → ℝ) :
    energy X u = (∑ i, u i) ^ 2 * (X - root n) + energy 0 (centered u) := by
  rw [← energy_zeroSum_eq X 0 (centered u) (centered_sum u)]
  unfold centered
  rw [energy_sub_smul_coefficients]
  ring

theorem energy_normalized_completion {n : ℕ} (X : ℝ)
    (u : Fin (n + 1) → ℝ) (hu : (∑ i, u i) = 1) :
    energy X u = X - root n + energy 0 (u - coefficients n) := by
  simpa only [centered, hu, one_smul, one_pow, one_mul] using energy_completion X u

/-! ## Adjacent differences and the strictly positive remainder -/

/-- Coefficients of (1-t) times the polynomial with coefficient vector q. -/
def differenceVec {n : ℕ} (q : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) q 0 -
    Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 q

theorem differenceVec_zero (n : ℕ) :
    differenceVec (0 : Fin n → ℝ) = 0 := by
  have hs : Fin.snoc (α := fun _ : Fin (n + 1) => ℝ)
      (0 : Fin n → ℝ) 0 = 0 := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hc : Fin.cons (α := fun _ : Fin (n + 1) => ℝ)
      0 (0 : Fin n → ℝ) = 0 := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  simp only [differenceVec, hs, hc, sub_self]

theorem differenceVec_sum {n : ℕ} (q : Fin n → ℝ) :
    (∑ i, differenceVec q i) = 0 := by
  simp [differenceVec, Finset.sum_sub_distrib]

/-- Finite summation by parts for adjacent coefficient differences. -/
theorem differenceVec_dotProduct {n : ℕ} (q : Fin n → ℝ)
    (v : Fin (n + 1) → ℝ) :
    differenceVec q ⬝ᵥ v =
      ∑ i, q i * (v i.castSucc - v i.succ) := by
  unfold differenceVec
  rw [sub_dotProduct]
  change (∑ i, Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) q 0 i * v i) -
    (∑ i, Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 q i * v i) = _
  rw [Fin.sum_univ_castSucc
      (fun i => Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) q 0 i * v i),
    Fin.sum_univ_succ
      (fun i => Fin.cons (α := fun _ : Fin (n + 1) => ℝ) 0 q i * v i)]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero,
    Fin.cons_succ, zero_mul, add_zero, zero_add]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Every zero-sum vector is an adjacent difference, including order zero. -/
theorem exists_differenceVec_of_sum_eq_zero :
    ∀ n : ℕ, ∀ w : Fin (n + 1) → ℝ, (∑ i, w i) = 0 →
      ∃ q : Fin n → ℝ, differenceVec q = w := by
  intro n
  induction n with
  | zero =>
      intro w hw
      refine ⟨0, ?_⟩
      rw [differenceVec_zero]
      funext i
      have hi : i = 0 := Fin.ext (by omega)
      subst i
      have h0 : w 0 = 0 := by simpa using hw
      exact h0.symm
  | succ n ih =>
      intro w hw
      let t : Fin (n + 1) → ℝ :=
        Fin.cons (α := fun _ : Fin (n + 1) => ℝ)
          (w 0 + w (0 : Fin (n + 1)).succ)
          (fun i : Fin n => w i.succ.succ)
      have ht : (∑ i, t i) = 0 := by
        have h := hw
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
        simpa [t, add_assoc] using h
      obtain ⟨q, hq⟩ := ih t ht
      refine ⟨Fin.cons (α := fun _ : Fin (n + 1) => ℝ) (w 0) q, ?_⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [differenceVec, ← Fin.cons_snoc_eq_snoc_cons]
      · refine Fin.cases ?_ (fun k => ?_) j
        · have hq0 : Fin.snoc (α := fun _ : Fin (n + 1) => ℝ) q 0 0 =
              w 0 + w (0 : Fin (n + 1)).succ := by
            simpa [differenceVec, t] using congrFun hq (0 : Fin (n + 1))
          simp only [differenceVec, ← Fin.cons_snoc_eq_snoc_cons,
            Pi.sub_apply, Fin.cons_succ, Fin.cons_zero]
          rw [hq0]
          ring
        · simpa only [differenceVec, ← Fin.cons_snoc_eq_snoc_cons,
            Pi.sub_apply, Fin.cons_succ, t] using congrFun hq k.succ

private theorem harmonicReal_succ (s : ℕ) :
    (harmonic 3 (s + 1) : ℝ) =
      (harmonic 3 s : ℝ) + 1 / (((s + 1 : ℕ) : ℝ) ^ 3) := by
  have h := congrArg (fun q : ℚ => (q : ℝ))
    (Zeta3ReciprocalCubes.harmonic_succ 3 s)
  simpa using h

/-- The exact second difference, with its sign fixed explicitly. -/
theorem momentMatrix_second_difference (n : ℕ) (X : ℝ) (i j : Fin n) :
    momentMatrix n X i.castSucc j.castSucc -
        momentMatrix n X i.castSucc j.succ -
        momentMatrix n X i.succ j.castSucc +
        momentMatrix n X i.succ j.succ =
      Zeta3CauchyPositivity.cubeDifference n i j := by
  have h0 := harmonicReal_succ (i.val + j.val)
  have h1 := harmonicReal_succ (i.val + j.val + 1)
  simp only [Nat.cast_add, Nat.cast_one] at h0 h1
  have hden : (i.val : ℝ) + (j.val : ℝ) + 1 + 1 =
      (i.val : ℝ) + (j.val : ℝ) + 2 := by ring
  rw [hden] at h1
  simp only [momentMatrix, Matrix.of_apply, Fin.val_castSucc, Fin.val_succ,
    Zeta3CauchyPositivity.cubeDifference]
  rw [show i.val + (j.val + 1) = i.val + j.val + 1 by omega,
    show (i.val + 1) + j.val = i.val + j.val + 1 by omega,
    show (i.val + 1) + (j.val + 1) = (i.val + j.val + 1) + 1 by omega]
  linarith

private theorem momentMatrix_mulVec_differenceVec (n : ℕ) (X : ℝ)
    (q : Fin n → ℝ) (i : Fin (n + 1)) :
    ((momentMatrix n X) *ᵥ differenceVec q) i =
      ∑ j, q j *
        (momentMatrix n X i j.castSucc - momentMatrix n X i j.succ) := by
  change (fun j => momentMatrix n X i j) ⬝ᵥ differenceVec q = _
  rw [dotProduct_comm]
  exact differenceVec_dotProduct q (fun j => momentMatrix n X i j)

/-- The zero-sum quadratic form is exactly the positive cube-difference form. -/
theorem energy_differenceVec {n : ℕ} (X : ℝ) (q : Fin n → ℝ) :
    energy X (differenceVec q) =
      q ⬝ᵥ ((Zeta3CauchyPositivity.cubeDifference n) *ᵥ q) := by
  unfold energy
  rw [differenceVec_dotProduct]
  simp_rw [momentMatrix_mulVec_differenceVec]
  calc
    _ = ∑ i, ∑ j, q i * q j *
        (momentMatrix n X i.castSucc j.castSucc -
          momentMatrix n X i.castSucc j.succ -
          momentMatrix n X i.succ j.castSucc +
          momentMatrix n X i.succ j.succ) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp_rw [momentMatrix_second_difference]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

theorem energy_zeroSum_pos {n : ℕ} (X : ℝ) (u : Fin (n + 1) → ℝ)
    (hu : (∑ i, u i) = 0) (hne : u ≠ 0) : 0 < energy X u := by
  obtain ⟨q, hq⟩ := exists_differenceVec_of_sum_eq_zero n u hu
  have hq0 : q ≠ 0 := by
    intro hz
    apply hne
    rw [← hq, hz, differenceVec_zero]
  rw [← hq, energy_differenceVec]
  simpa only [star_trivial] using
    (Zeta3CauchyPositivity.cubeDifference_posDef n).dotProduct_mulVec_pos hq0

theorem energy_zeroSum_nonneg {n : ℕ} (X : ℝ) (u : Fin (n + 1) → ℝ)
    (hu : (∑ i, u i) = 0) : 0 ≤ energy X u := by
  by_cases hz : u = 0
  · simp [hz, energy]
  · exact (energy_zeroSum_pos X u hu hz).le

/-- The existing annihilator attains the exact minimum at every real X. -/
theorem energy_normalized_minimum {n : ℕ} (X : ℝ)
    (u : Fin (n + 1) → ℝ) (hu : (∑ i, u i) = 1) :
    X - root n ≤ energy X u := by
  have hs : (∑ i, (u - coefficients n) i) = 0 := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hu, coefficients_sum, sub_self]
  have hp := energy_zeroSum_nonneg 0 (u - coefficients n) hs
  rw [energy_normalized_completion X u hu]
  exact le_add_of_nonneg_right hp

theorem energy_normalized_eq_iff {n : ℕ} (X : ℝ)
    (u : Fin (n + 1) → ℝ) (hu : (∑ i, u i) = 1) :
    energy X u = X - root n ↔ u = coefficients n := by
  constructor
  · intro he
    by_contra hne
    have hs : (∑ i, (u - coefficients n) i) = 0 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hu, coefficients_sum, sub_self]
    have hp := energy_zeroSum_pos 0 (u - coefficients n) hs (sub_ne_zero.mpr hne)
    have hc := energy_normalized_completion X u hu
    linarith
  · intro he
    subst u
    exact energy_coefficients n X

/-- Specialization to the actual zeta value; no error estimate is asserted. -/
theorem zeta3_energy_coefficients (n : ℕ) :
    energy (oddZeta 1) (coefficients n) = oddZeta 1 - root n :=
  energy_coefficients n (oddZeta 1)

theorem zeta3_normalized_minimum {n : ℕ} (u : Fin (n + 1) → ℝ)
    (hu : (∑ i, u i) = 1) :
    oddZeta 1 - root n ≤ energy (oddZeta 1) u :=
  energy_normalized_minimum (oddZeta 1) u hu

end AttackOnZeta.Zeta3MomentQuadratic
