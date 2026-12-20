import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.main
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging separated cutoffs

Indices start at zero. In §52 take D i = 1 + Eᵢ. The finite estimate
uses only positivity and the geometric correlation bound. The multiplier
data and unboundedness of the accumulated mass enter separately.
-/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

open Finset

def decayKernel (i j : ℕ) : ℝ := (1 / 2 : ℝ) ^ ((i - j) + (j - i))

theorem decayKernel_symm (i j : ℕ) : decayKernel i j = decayKernel j i := by
  unfold decayKernel
  rw [Nat.add_comm (i - j)]

private theorem half_sum_le (J : ℕ) : (∑ j ∈ range J, (1 / 2 : ℝ) ^ j) ≤ 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ']
    simp only [pow_succ, ← sum_mul, pow_zero]
    linarith

private theorem geometric_row_aux (i J : ℕ) :
    (∑ j ∈ range J, decayKernel i j) ≤ 3 - (1 / 2 : ℝ) ^ i := by
  induction J generalizing i with
  | zero =>
    have h : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [range_zero, sum_empty]
    linarith
  | succ J ih =>
    cases i with
    | zero =>
      rw [show (3 : ℝ) - (1 / 2 : ℝ) ^ (0 : ℕ) = 2 by norm_num]
      simpa [decayKernel] using half_sum_le (J + 1)
    | succ i =>
      have hs (j : ℕ) : decayKernel (i + 1) (j + 1) = decayKernel i j := by
        simp [decayKernel]
      have hz : decayKernel (i + 1) 0 = (1 / 2 : ℝ) ^ (i + 1) := by
        simp [decayKernel]
      rw [sum_range_succ']
      simp only [hs, hz, pow_succ]
      linarith only [ih i]

theorem geometric_row_le (i J : ℕ) : (∑ j ∈ range J, decayKernel i j) ≤ 3 :=
  (geometric_row_aux i J).trans (sub_le_self _ (by positivity))

private theorem kernel_sum_le (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) (J : ℕ) :
    (∑ i ∈ range J, ∑ j ∈ range J, A i * decayKernel i j) ≤ 3 * ∑ i ∈ range J, A i := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum, mul_comm 3]
  exact mul_le_mul_of_nonneg_left (geometric_row_le i J) (hA i)

private theorem pair_upper {u v X Y R K : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ X) (hy : 0 ≤ Y) (hk : 0 ≤ K)
    (hr : |R| ≤ 5 * Real.sqrt (X * Y) * K) :
    u * (v * R) ≤ 5 / 2 * (u ^ 2 * X * K + v ^ 2 * Y * K) := by
  have ha : 2 * (u * Real.sqrt X) * (v * Real.sqrt Y) ≤ u ^ 2 * X + v ^ 2 * Y := by
    calc
      _ ≤ (u * Real.sqrt X) ^ 2 + (v * Real.sqrt Y) ^ 2 := by
        nlinarith only [sq_nonneg (u * Real.sqrt X - v * Real.sqrt Y)]
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy]
  calc
    _ ≤ u * (v * (5 * Real.sqrt (X * Y) * K)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((le_abs_self R).trans hr) hv) hu
    _ = 5 / 2 * (2 * (u * Real.sqrt X) * (v * Real.sqrt Y)) * K := by
      rw [Real.sqrt_mul hx]
      ring
    _ ≤ 5 / 2 * (u ^ 2 * X + v ^ 2 * Y) * K :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num)) hk
    _ = _ := by ring

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Schur bound for any finite list of nonnegative weights. -/
theorem geometric_sum_sq_le {D w : ℕ → ℝ} {y : ℕ → H} {J : ℕ}
    (hD : ∀ i, 0 < D i) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i < J, ∀ j < J,
      |inner ℝ (y i) (y j)| ≤ 5 * Real.sqrt (D i * D j) * decayKernel i j) :
    ‖∑ i ∈ range J, w i • y i‖ ^ 2 ≤ 15 * ∑ i ∈ range J, w i ^ 2 * D i := by
  let A (i : ℕ) := w i ^ 2 * D i
  have hA (i : ℕ) : 0 ≤ A i := mul_nonneg (sq_nonneg _) (hD i).le
  have hleft := kernel_sum_le A hA J
  have hright : (∑ i ∈ range J, ∑ j ∈ range J, A j * decayKernel j i) ≤
      3 * ∑ i ∈ range J, A i := by
    rw [sum_comm]
    exact hleft
  calc
    _ ≤ 5 / 2 * ((∑ i ∈ range J, ∑ j ∈ range J, A i * decayKernel i j) +
        (∑ i ∈ range J, ∑ j ∈ range J, A j * decayKernel j i)) := by
      rw [← real_inner_self_eq_norm_sq, sum_inner, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [inner_sum, ← sum_add_distrib, mul_sum]
      refine sum_le_sum fun j hj => ?_
      rw [real_inner_smul_left, real_inner_smul_right, decayKernel_symm j i]
      exact pair_upper (hw i) (hw j) (hD i).le (hD j).le
        (by unfold decayKernel; positivity) (hc i (mem_range.mp hi) j (mem_range.mp hj))
    _ ≤ 5 / 2 * (3 * (∑ i ∈ range J, A i) + 3 * (∑ i ∈ range J, A i)) :=
      mul_le_mul_of_nonneg_left (add_le_add hleft hright) (by norm_num)
    _ = _ := by unfold A; ring

def cutoffMass (D : ℕ → ℝ) (J : ℕ) : ℝ := ∑ i ∈ range J, 1 / D i

def cutoffWeight (D : ℕ → ℝ) (J i : ℕ) : ℝ := (1 / D i) / cutoffMass D J

def cutoffAverage (D : ℕ → ℝ) (y : ℕ → H) (J : ℕ) : H :=
  ∑ i ∈ range J, cutoffWeight D J i • y i

variable {D : ℕ → ℝ} {y : ℕ → H} {J : ℕ}

theorem cutoffMass_pos (hD : ∀ i, 0 < D i) (hJ : 0 < J) : 0 < cutoffMass D J := by
  unfold cutoffMass
  exact Finset.sum_pos (fun i _ => one_div_pos.mpr (hD i)) ⟨0, mem_range.mpr hJ⟩

theorem cutoffWeight_sum (hD : ∀ i, 0 < D i) (hJ : 0 < J) :
    (∑ i ∈ range J, cutoffWeight D J i) = 1 := by
  unfold cutoffWeight
  rw [← Finset.sum_div]
  exact div_self (cutoffMass_pos hD hJ).ne'

theorem cutoffWeight_energy (hD : ∀ i, 0 < D i) (hJ : 0 < J) :
    (∑ i ∈ range J, cutoffWeight D J i ^ 2 * D i) = 1 / cutoffMass D J := by
  have hW := cutoffMass_pos hD hJ
  calc
    _ = ∑ i ∈ range J, (1 / D i) / cutoffMass D J ^ 2 := by
      refine sum_congr rfl fun i _ => ?_
      have hi := hD i
      unfold cutoffWeight
      field_simp [hi.ne', hW.ne'] <;> ring
    _ = _ := by
      rw [← Finset.sum_div]
      change cutoffMass D J / cutoffMass D J ^ 2 = 1 / cutoffMass D J
      field_simp [hW.ne'] <;> ring

/-- Inequality (120) at any one positive cutoff. -/
theorem average_sq_le (hD : ∀ i, 0 < D i) (hJ : 0 < J)
    (hc : ∀ i < J, ∀ j < J,
      |inner ℝ (y i) (y j)| ≤ 5 * Real.sqrt (D i * D j) * decayKernel i j) :
    ‖cutoffAverage D y J‖ ^ 2 ≤ 15 / cutoffMass D J := by
  have hw (i : ℕ) : 0 ≤ cutoffWeight D J i :=
    div_nonneg (one_div_pos.mpr (hD i)).le (cutoffMass_pos hD hJ).le
  have h := geometric_sum_sq_le hD hw hc
  rw [cutoffWeight_energy hD hJ, ← mul_div_assoc, mul_one] at h
  exact h

/-- The multiplier step in the real Hardy space. The intended target is
the constant one, the seed is T, and M is the closed real span of the
polynomial multiples. Only linearity and the displayed estimates are used. -/
structure MultiplierData (M : Submodule ℝ H) (target seed : H) (y : ℕ → H) : Prop where
  remainder : ∀ i, seed - y i ∈ M
  lower : ∀ z ∈ M, hardyDefect ≤ ‖target - z‖ ^ 2
  multiplier : ∀ p : ℕ, 0 < p → ∃ P : H →ₗ[ℝ] H,
    (∀ z ∈ M, P z ∈ M) ∧ ‖target - P seed‖ ≤ 1 / Real.sqrt (p : ℝ) ∧
      ∀ z, ‖P z‖ ≤ (3 * ((p : ℝ) + 1) / 2) * ‖z‖

def AverageBound (W : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, 0 < p → ∀ J : ℕ, 0 < J →
    Real.sqrt hardyDefect ≤ 1 / Real.sqrt (p : ℝ) +
      (3 * ((p : ℝ) + 1) / 2) * Real.sqrt (15 / W J)

def UnboundedMass (W : ℕ → ℝ) : Prop :=
  ∀ B : ℝ, ∃ J : ℕ, 0 < J ∧ B < W J

variable {M : Submodule ℝ H} {target seed : H}

/-- Inequality (119) from the correlation and multiplier estimates. -/
theorem average_bound (hD : ∀ i, 0 < D i)
    (hc : ∀ i j, |inner ℝ (y i) (y j)| ≤ 5 * Real.sqrt (D i * D j) * decayKernel i j)
    (hm : MultiplierData M target seed y) : AverageBound (cutoffMass D) := by
  intro p hp J hJ
  have hav := average_sq_le (y := y) hD hJ (fun i _ j _ => hc i j)
  have hn := Real.sqrt_le_sqrt hav
  rw [Real.sqrt_sq (norm_nonneg _)] at hn
  have hz : seed - cutoffAverage D y J ∈ M := by
    have hs : (∑ i ∈ range J, cutoffWeight D J i • (seed - y i)) ∈ M :=
      M.sum_mem (fun i _ => M.smul_mem _ (hm.remainder i))
    simp only [smul_sub, sum_sub_distrib, ← Finset.sum_smul, cutoffWeight_sum hD hJ,
      one_smul] at hs
    exact hs
  obtain ⟨P, hP, hseed, hop⟩ := hm.multiplier p hp
  have hd := Real.sqrt_le_sqrt (hm.lower _ (hP _ hz))
  rw [Real.sqrt_sq (norm_nonneg _)] at hd
  have he : target - P (seed - cutoffAverage D y J) =
      target - P seed + P (cutoffAverage D y J) := by
    rw [map_sub]
    abel
  rw [he] at hd
  exact hd.trans ((norm_add_le _ _).trans (add_le_add hseed
    ((hop _).trans (mul_le_mul_of_nonneg_left hn (by positivity)))))

private theorem sqrt_ratio_lt {a ε b : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    (hb : a / ε ^ 2 < b) : Real.sqrt (a / b) < ε := by
  have he := sq_pos_of_pos hε
  have hb' : 0 < b := (div_nonneg ha he.le).trans_lt hb
  have ht : a / b < ε ^ 2 := by
    rw [div_lt_iff₀ hb', mul_comm]
    exact (div_lt_iff₀ he).mp hb
  have h := Real.sqrt_lt_sqrt (div_nonneg ha hb'.le) ht
  rwa [Real.sqrt_sq hε.le] at h

/-- Choose the polynomial degree first, then the averaging length. -/
theorem hardyDefect_zero_of_average_bound {W : ℕ → ℝ} (hb : AverageBound W)
    (hu : UnboundedMass W) : hardyDefect = 0 := by
  refine le_antisymm ?_ hardyDefect_nonneg
  apply le_of_not_gt
  intro hd
  let ε := Real.sqrt hardyDefect / 2
  have hε : 0 < ε := half_pos (Real.sqrt_pos.mpr hd)
  obtain ⟨p, hp⟩ := exists_nat_gt (1 / ε ^ 2)
  have hp0 : 0 < (p : ℝ) := lt_trans (by positivity) hp
  have hfirst := sqrt_ratio_lt zero_le_one hε hp
  rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at hfirst
  let B := 3 * ((p : ℝ) + 1) / 2
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨J, hJ, hW⟩ := hu (15 / (ε / B) ^ 2)
  have hsecond : B * Real.sqrt (15 / W J) < ε := by
    rw [mul_comm, ← lt_div_iff₀ hB]
    exact sqrt_ratio_lt (by norm_num) (div_pos hε hB) hW
  have h := (hb p (Nat.cast_pos.mp hp0) J hJ).trans_lt (add_lt_add hfirst hsecond)
  exact (lt_irrefl _ (h.trans_eq (add_halves _)))

theorem certificates_of_average_bound (ha : BaseEnergy exactMass) {W : ℕ → ℝ}
    (hb : AverageBound W) (hu : UnboundedMass W) : CofinalCertificates :=
  certificates_of_energy_zero ha (hardyDefect_zero_of_average_bound hb hu)

theorem certificates_of_average (ha : BaseEnergy exactMass) (hD : ∀ i, 0 < D i)
    (hc : ∀ i j, |inner ℝ (y i) (y j)| ≤ 5 * Real.sqrt (D i * D j) * decayKernel i j)
    (hm : MultiplierData M target seed y) (hu : UnboundedMass (cutoffMass D)) :
    CofinalCertificates :=
  certificates_of_average_bound ha (average_bound hD hc hm) hu

end PrimeRadialHeatIsometry.PrincipalBridge.Cofinal

end
