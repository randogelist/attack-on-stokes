import EmporerAllDimensions.HerglotzDynamics.Spine.Series
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A positive matrix atom retains the phase of a complex coordinate.
The upper-half-plane inequality is tested on all nonzero complex vectors. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics

open Filter
open scoped ComplexConjugate Topology

abbrev Block := Matrix (Fin 2) (Fin 2) ℂ

def atom (a : ℂ) : Block := !![1, a; conj a, 1 + conj a * a]

def quad (A : Block) (x y : ℂ) : ℂ :=
  conj x * (A 0 0 * x + A 0 1 * y) + conj y * (A 1 0 * x + A 1 1 * y)

theorem atom_det (a : ℂ) : (atom a).det = 1 := by
  rw [atom, Matrix.det_fin_two_of]
  ring

def energy (a x y : ℂ) : ℝ := Complex.normSq (x + a * y) + Complex.normSq y

theorem atom_quad (a x y : ℂ) : quad (atom a) x y = (energy a x y : ℂ) := by
  change conj x * (1 * x + a * y) + conj y * (conj a * x + (1 + conj a * a) * y) = _
  rw [energy, Complex.ofReal_add, Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self, map_add, map_mul]
  ring

theorem energy_pos (a x y : ℂ) (h : x ≠ 0 ∨ y ≠ 0) : 0 < energy a x y := by
  by_cases hy : y = 0
  · have hx := h.resolve_right (not_not.mpr hy)
    simpa [energy, hy] using (Complex.normSq_pos.mpr hx)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr hy)

def dyad (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem dyad_pos (n : ℕ) : 0 < dyad n := pow_pos (by norm_num) n

theorem dyad_injective : Function.Injective dyad := by
  have hd : StrictAnti dyad := strictAnti_nat_of_succ_lt fun n => by
    change (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (dyad_pos n) (by norm_num)
  exact hd.injective

theorem dyad_summable : Summable dyad :=
  summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)

def mass (a : ℕ → ℂ) (i j : Fin 2) (n : ℕ) : ℂ :=
  (dyad n : ℂ) * atom (a n) i j

def FiniteMass (a : ℕ → ℂ) : Prop :=
  ∀ i j : Fin 2, Summable (fun n => ‖mass a i j n‖)

theorem atom_bound {a : ℂ} (ha : ‖a‖ ≤ 1) (i j : Fin 2) : ‖atom a i j‖ ≤ 2 := by
  have hb : ‖1 + conj a * a‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_one, norm_mul, Complex.norm_conj]
    linarith [mul_le_mul ha ha (norm_nonneg a) zero_le_one]
  fin_cases i <;> fin_cases j
  · change ‖(1 : ℂ)‖ ≤ 2
    norm_num
  · change ‖a‖ ≤ 2
    linarith
  · change ‖conj a‖ ≤ 2
    rw [Complex.norm_conj]
    linarith
  · exact hb

theorem mass_bound {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) (i j : Fin 2) (n : ℕ) :
    ‖mass a i j n‖ ≤ dyad n * 2 := by
  rw [mass, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (dyad_pos n)]
  exact mul_le_mul_of_nonneg_left (atom_bound (ha n) i j) (dyad_pos n).le

theorem finiteMass_of_unit {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) : FiniteMass a :=
  fun i j => Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (mass_bound ha i j) (dyad_summable.mul_right 2)

def transform (a : ℕ → ℂ) (z : ℂ) : Block :=
  Matrix.of fun i j => cauchy dyad (mass a i j) z

def StrictHerglotz (H : ℂ → Block) : Prop :=
  ∀ z : ℂ, 0 < z.im →
    (∀ i j, DifferentiableAt ℂ (fun u => H u i j) z) ∧
    ∀ x y : ℂ, x ≠ 0 ∨ y ≠ 0 → 0 < (quad (H z) x y).im

theorem quad_series {a : ℕ → ℂ} (ha : FiniteMass a) {z : ℂ} (hz : 0 < z.im)
    (x y : ℂ) :
    HasSum (fun n => ((dyad n * energy (a n) x y : ℝ) : ℂ) / ((dyad n : ℂ) - z))
      (quad (transform a z) x y) := by
  have hs (i j : Fin 2) :
      HasSum (fun n => mass a i j n / ((dyad n : ℂ) - z)) (transform a z i j) :=
    (cauchy_summable dyad (ha i j) hz).hasSum
  have row (i : Fin 2) := ((hs i 0).mul_right x).add ((hs i 1).mul_right y)
  refine (((row 0).mul_left (conj x)).add ((row 1).mul_left (conj y))).congr_fun ?_
  intro n
  simp only [Complex.ofReal_mul, ← atom_quad, quad, mass, div_eq_mul_inv]
  ring

theorem transform_strict {a : ℕ → ℂ} (ha : FiniteMass a) : StrictHerglotz (transform a) := by
  intro z hz
  refine ⟨fun i j => cauchy_differentiable dyad (ha i j) hz, ?_⟩
  intro x y hxy
  have hs := Complex.hasSum_im (quad_series ha hz x y)
  have hp (n : ℕ) :
      0 < (((dyad n * energy (a n) x y : ℝ) : ℂ) / ((dyad n : ℂ) - z)).im := by
    have hn : (dyad n : ℂ) - z ≠ 0 :=
      norm_pos_iff.mp (hz.trans_le (cauchy_height _ z))
    simp only [Complex.div_im, Complex.ofReal_im, Complex.ofReal_re, Complex.sub_im,
      zero_mul, zero_div, zero_sub, mul_neg, neg_div, neg_neg]
    exact div_pos (mul_pos (mul_pos (dyad_pos n) (energy_pos _ _ _ hxy)) hz)
      (Complex.normSq_pos.mpr hn)
  exact (hs.summable.tsum_pos (fun n => (hp n).le) 0 (hp 0)).trans_eq hs.tsum_eq

theorem transform_boundary {a : ℕ → ℂ} (ha : FiniteMass a) (k : ℕ) (i j : Fin 2) :
    Tendsto (fun y : ℝ => (-Complex.I * (y : ℂ)) *
      transform a ((dyad k : ℂ) + Complex.I * (y : ℂ)) i j) (𝓝[>] 0) (𝓝 (mass a i j k)) :=
  cauchy_recover dyad_injective (ha i j) k

/-- The upper right entry alone distinguishes the sequences. -/
theorem transform_injective {a b : ℕ → ℂ} (ha : FiniteMass a) (hb : FiniteMass b)
    (h : ∀ z : ℂ, 0 < z.im → transform a z 0 1 = transform b z 0 1) : a = b := by
  have he := cauchy_injective dyad_injective (ha 0 1) (hb 0 1) h
  funext n
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (dyad_pos n).ne') (congrFun he n)

#print axioms transform_strict
#print axioms transform_boundary
#print axioms transform_injective

end EmporerAllDimensions.HerglotzDynamics
end
