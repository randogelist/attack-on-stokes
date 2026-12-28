import AlgebraicNormality.Spine.Grid

/-!
# Residual energy for finite normal equations

The array `P` may be arbitrary. The positive penalty gives an invertible
normal operator even when the sampling rows are linearly dependent.
-/

noncomputable section

open Filter Finset Topology
open scoped ComplexConjugate

namespace AlgebraicNormality.Analytic

/-- Coefficients of an array of sample weights, with the original normalization. -/
def coeff {H : ℕ} (P : Fin H → Fin H → ℂ) (w : Fin H → ℂ) (h : Fin H) : ℂ :=
  (∑ i, P i h * w i) / (H : ℂ)

/-- Evaluation of the fitted polynomial on the sample rows. -/
def fit {H : ℕ} (P : Fin H → Fin H → ℂ) (a : Fin H → ℂ) (i : Fin H) : ℂ :=
  ∑ h, conj (P i h) * a h

/-- Pair the solution with the coefficient vector of the original weights. -/
def ridgeLoss {H : ℕ} (P : Fin H → Fin H → ℂ) (a : Fin H → ℂ) : ℝ :=
  (∑ h, conj (a h) * coeff P (fun _ => 1) h).re

/-- The residual coefficients equal the penalty times the fitted coefficients. -/
def Stationary {H : ℕ} (P : Fin H → Fin H → ℂ) (L : ℝ) (a : Fin H → ℂ) : Prop :=
  ∀ h, coeff P (fun i => 1 - fit P a i) h = (L : ℂ) * a h

private lemma coeff_pair {H : ℕ} (P : Fin H → Fin H → ℂ) (a w : Fin H → ℂ) :
    (∑ h, conj (a h) * coeff P w h) =
      (∑ i, conj (fit P a i) * w i) / (H : ℂ) := by
  simp only [coeff, fit, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum,
    map_sum, map_mul, starRingEnd_self_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun h _ => ?_
  ring

private lemma pair_self_energy {H : ℕ} (a : Fin H → ℂ) :
    (∑ h, conj (a h) * a h) = (coefficientEnergy a : ℂ) := by
  unfold coefficientEnergy
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private def ridgeOperator {H : ℕ} (P : Fin H → Fin H → ℂ) (L : ℝ) :
    (Fin H → ℂ) →ₗ[ℂ] (Fin H → ℂ) where
  toFun a h := (L : ℂ) * a h + coeff P (fit P a) h
  map_add' a d := by
    funext h
    change (L : ℂ) * (a h + d h) + coeff P (fit P (a + d)) h =
      ((L : ℂ) * a h + coeff P (fit P a) h) + ((L : ℂ) * d h + coeff P (fit P d) h)
    simp only [coeff, fit, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
    ring
  map_smul' c a := by
    funext h
    change (L : ℂ) * (c * a h) + coeff P (fit P (c • a)) h =
      c * ((L : ℂ) * a h + coeff P (fit P a) h)
    have hf : fit P (c • a) = fun i => c * fit P a i := by
      funext i
      simp only [fit, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hg : coeff P (fun i => c * fit P a i) h = c * coeff P (fit P a) h := by
      simp only [coeff, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hf, hg]
    ring

private lemma ridgeOperator_apply {H : ℕ} (P : Fin H → Fin H → ℂ)
    (L : ℝ) (a : Fin H → ℂ) (h : Fin H) :
    ridgeOperator P L a h = (L : ℂ) * a h + coeff P (fit P a) h := rfl

private lemma stationary_iff_operator {H : ℕ} (P : Fin H → Fin H → ℂ)
    (L : ℝ) (a : Fin H → ℂ) :
    Stationary P L a ↔ ridgeOperator P L a = coeff P (fun _ => 1) := by
  have hsub (h : Fin H) : coeff P (fun i => 1 - fit P a i) h =
      coeff P (fun _ => 1) h - coeff P (fit P a) h := by
    simp only [coeff, mul_sub, Finset.sum_sub_distrib, sub_div]
  constructor
  · intro hs
    funext h
    rw [ridgeOperator_apply]
    exact (sub_eq_iff_eq_add.mp ((hsub h).symm.trans (hs h))).symm
  · intro he h
    rw [hsub, sub_eq_iff_eq_add]
    exact (congrFun he h).symm

private lemma ridgeOperator_energy {H : ℕ} (P : Fin H → Fin H → ℂ)
    (L : ℝ) (a : Fin H → ℂ) :
    (∑ h, conj (a h) * ridgeOperator P L a h).re =
      coefficientEnergy (fit P a) / (H : ℝ) + L * coefficientEnergy a := by
  have hsplit : (∑ h, conj (a h) * ridgeOperator P L a h) =
      (∑ h, conj (a h) * coeff P (fit P a) h) +
      (L : ℂ) * (∑ h, conj (a h) * a h) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [ridgeOperator_apply]
    ring
  rw [hsplit, coeff_pair, pair_self_energy, pair_self_energy, Complex.add_re,
    Complex.div_natCast_re, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- At a stationary point the loss splits into the mean squared size of
the fit and the squared energy of the residual coefficients divided by `L`. -/
theorem ridge_identity {H : ℕ} (P : Fin H → Fin H → ℂ) {L : ℝ} (hL : 0 < L)
    (a : Fin H → ℂ) (hs : Stationary P L a) :
    ridgeLoss P a = coefficientEnergy (fit P a) / (H : ℝ) +
      coefficientEnergy (coeff P (fun i => 1 - fit P a i)) / L := by
  have hres : coefficientEnergy (coeff P (fun i => 1 - fit P a i)) =
      L ^ 2 * coefficientEnergy a := by
    unfold coefficientEnergy
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [hs h, norm_mul, Complex.norm_of_nonneg hL.le, mul_pow]
  unfold ridgeLoss
  rw [← (stationary_iff_operator P L a).mp hs, ridgeOperator_energy, hres]
  apply congrArg (fun v : ℝ => coefficientEnergy (fit P a) / (H : ℝ) + v)
  rw [eq_div_iff hL.ne']
  ring

private lemma ridgeOperator_injective {H : ℕ} (P : Fin H → Fin H → ℂ)
    {L : ℝ} (hL : 0 < L) : Function.Injective (ridgeOperator P L) := by
  intro a d had
  have hz : ridgeOperator P L (a - d) = 0 := by rw [map_sub, had, sub_self]
  have hid := ridgeOperator_energy P L (a - d)
  rw [hz] at hid
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.zero_re] at hid
  have hfit : 0 ≤ coefficientEnergy (fit P (a - d)) / (H : ℝ) := by
    unfold coefficientEnergy
    exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg _)
  have henergy : coefficientEnergy (a - d) ≤ 0 := by
    by_contra! hp
    linarith only [hid, hfit, mul_pos hL hp]
  apply sub_eq_zero.mp
  funext h
  have hle : ‖(a - d) h‖ ^ 2 ≤ coefficientEnergy (a - d) := by
    unfold coefficientEnergy
    exact Finset.single_le_sum (f := fun i => ‖(a - d) i‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ h)
  have hsq : ‖(a - d) h‖ ^ 2 = 0 := le_antisymm (hle.trans henergy) (sq_nonneg _)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

/-- A positive penalty guarantees a solution for every finite sampling array. -/
theorem stationary_exists {H : ℕ} (P : Fin H → Fin H → ℂ) {L : ℝ} (hL : 0 < L) :
    ∃ a, Stationary P L a := by
  obtain ⟨a, ha⟩ := LinearMap.surjective_of_injective
    (ridgeOperator_injective P hL) (coeff P (fun _ => 1))
  exact ⟨a, (stationary_iff_operator P L a).mpr ha⟩

/-- In particular, the vanishing criterion cannot choose a favorable solution. -/
theorem stationary_unique {H : ℕ} (P : Fin H → Fin H → ℂ) {L : ℝ} (hL : 0 < L)
    {a d : Fin H → ℂ} (ha : Stationary P L a) (hd : Stationary P L d) : a = d :=
  ridgeOperator_injective P hL (((stationary_iff_operator P L a).mp ha).trans
    ((stationary_iff_operator P L d).mp hd).symm)

/-- Inverse of the regularized Gram operator on the full sample space. -/
def inverseGram {H : ℕ} (P : Fin H → Fin H → ℂ) (L : ℝ) (hL : 0 < L) :
    (Fin H → ℂ) ≃ₗ[ℂ] (Fin H → ℂ) :=
  (LinearEquiv.ofBijective (ridgeOperator P L)
    ⟨ridgeOperator_injective P hL,
      LinearMap.surjective_of_injective (ridgeOperator_injective P hL)⟩).symm

/-- The value at a nonpositive penalty is immaterial for the limit. -/
def ridgeVector {H : ℕ} (P : Fin H → Fin H → ℂ) (L : ℝ) : Fin H → ℂ :=
  if hL : 0 < L then inverseGram P L hL (coeff P (fun _ => 1)) else 0

theorem ridgeVector_stationary {H : ℕ} (P : Fin H → Fin H → ℂ)
    {L : ℝ} (hL : 0 < L) : Stationary P L (ridgeVector P L) := by
  apply (stationary_iff_operator _ _ _).mpr
  rw [ridgeVector, dif_pos hL]
  exact (inverseGram P L hL).symm_apply_apply (coeff P (fun _ => 1))

def quadraticValue {H : ℕ} (P : Fin H → Fin H → ℂ) (L : ℝ) : ℝ :=
  ridgeLoss P (ridgeVector P L)

end AlgebraicNormality.Analytic

end
