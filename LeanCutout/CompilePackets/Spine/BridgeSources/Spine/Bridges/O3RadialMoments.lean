import Spine.Bridges.FourierShell
import Spine.Bridges.FourierScale
import Spine.Bridges.LatticeCriticalKernel
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# O3.4: homogeneous inverse moments from physical frequency volume

All radii are positive real radii, including arbitrarily small
Euclidean frequencies. The zero lattice frequency is excluded.
This is the radial input for a mixed H^(1/2) x H^((d-1)/2) product
into L². No fractional spatial embedding is assumed.

Candidate source; native compilation is still required.
-/
namespace AttackOnStokes.Bridges.O3RadialMoments
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option autoImplicit false

section Abstract
variable {X : Type*} [MeasurableSpace X] (mu : Measure X) (rho : X → ℝ)

def positiveBall (R : ℝ) : Set X := {x | 0 < rho x ∧ rho x ≤ R}

def Growth (d : ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ R : ℝ, 0 < R →
    mu (positiveBall rho R) ≤ C*ENNReal.ofReal (R^d)

def inverseMoment (q : ℕ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in positiveBall rho R, ENNReal.ofReal ((rho x)⁻¹^q) ∂mu

private def rad (R : ℝ) (j : ℕ) : ℝ := R*(1/2:ℝ)^j

private theorem rad_pos {R : ℝ} (hR : 0 < R) (j : ℕ) :
    0 < rad R j := by unfold rad; positivity

private theorem rad_next (R : ℝ) (j : ℕ) :
    rad R (j+1) = rad R j / 2 := by
  simp only [rad,pow_succ]
  ring

private def annulus (R : ℝ) (j : ℕ) : Set X :=
  {x | rad R (j+1) < rho x ∧ rho x ≤ rad R j}

private theorem annulus_cover {R : ℝ} (hR : 0 < R) :
    positiveBall rho R ⊆ ⋃ j : ℕ, annulus rho R j := by
  intro x hx
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (div_pos hx.1 hR) (by norm_num : (1/2:ℝ)<1)
  have ex : ∃ n : ℕ, rad R n < rho x :=
    ⟨n,by
      unfold rad
      rw [mul_comm R]
      exact (lt_div_iff₀ hR).mp hn⟩
  have hp : 0 < Nat.find ex := by
    by_contra! h
    have hz : Nat.find ex = 0 := by omega
    have hh := Nat.find_spec ex
    rw [hz] at hh
    simp only [rad,pow_zero,mul_one] at hh
    exact (not_lt_of_ge hx.2) hh
  let j := Nat.find ex-1
  have hj : Nat.find ex = j+1 := by dsimp [j]; omega
  have hlow := Nat.find_spec ex
  rw [hj] at hlow
  have hhigh : ¬ rad R j < rho x := Nat.find_min ex (by omega)
  exact mem_iUnion.mpr ⟨j,hlow,le_of_not_gt hhigh⟩

private theorem annulus_moment {p q : ℕ} {R : ℝ} (hR : 0 < R)
    (hp : 0 < p) (hrho : Measurable rho) (C : ℝ≥0∞)
    (growth : Growth mu rho (p+q) C) (j : ℕ) :
    (∫⁻ x in annulus rho R j, ENNReal.ofReal ((rho x)⁻¹^q) ∂mu) ≤
      C*ENNReal.ofReal ((2:ℝ)^q*R^p)*ENNReal.ofReal ((1/2:ℝ)^j) := by
  let L := rad R j
  let l := rad R (j+1)
  have hL : 0 < L := rad_pos hR j
  have hl : 0 < l := rad_pos hR (j+1)
  have hmeas : MeasurableSet (annulus rho R j) :=
    (measurableSet_lt measurable_const hrho).inter
      (measurableSet_le hrho measurable_const)
  have sub : annulus rho R j ⊆ positiveBall rho L :=
    fun x hx => ⟨hl.trans hx.1,hx.2⟩
  have hscale : l⁻¹^q*L^(p+q) = (2:ℝ)^q*L^p := by
    have he : l = L/2 := rad_next R j
    rw [he,pow_add,inv_pow,div_pow]
    field_simp [pow_ne_zero q hL.ne'] <;> ring
  have hpow : L^p ≤ R^p*(1/2:ℝ)^j := by
    unfold L rad
    rw [mul_pow]
    have h := pow_le_of_le_one
      (show 0 ≤ (1/2:ℝ)^j by positivity)
      (pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num)) hp.ne'
    exact mul_le_mul_of_nonneg_left h (by positivity)
  calc
    _ ≤ ∫⁻ x in annulus rho R j, ENNReal.ofReal (l⁻¹^q) ∂mu := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hmeas] with x hx
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        (inv_nonneg.mpr (hl.trans hx.1).le) (inv_anti₀ hl hx.1.le) q)
    _ = ENNReal.ofReal (l⁻¹^q)*mu (annulus rho R j) := by
      rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (l⁻¹^q)*(C*ENNReal.ofReal (L^(p+q))) :=
      mul_le_mul_right ((measure_mono sub).trans (growth L hL)) _
    _ = C*ENNReal.ofReal ((2:ℝ)^q*L^p) := by
      rw [mul_left_comm,← ENNReal.ofReal_mul (by positivity : 0≤l⁻¹^q),hscale]
    _ ≤ C*ENNReal.ofReal ((2:ℝ)^q*R^p*(1/2:ℝ)^j) := by
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^q*R^p),mul_assoc]

/-- At complementary positive integer weights p+q=d, the inverse
q-moment of the ball is O(R^p). The proof sums all inward annuli;
there is no infrared truncation. -/
theorem inverse_moment_bound {p q : ℕ} (hp : 0 < p)
    (hrho : Measurable rho) (C : ℝ≥0∞)
    (growth : Growth mu rho (p+q) C) {R : ℝ} (hR : 0 < R) :
    inverseMoment mu rho q R ≤
      (C*ENNReal.ofReal ((2:ℝ)^(q+1)))*ENNReal.ofReal (R^p) := by
  unfold inverseMoment
  calc
    _ ≤ ∫⁻ x in ⋃ j : ℕ, annulus rho R j, ENNReal.ofReal ((rho x)⁻¹^q) ∂mu :=
      lintegral_mono_set (annulus_cover rho hR)
    _ ≤ ∑' j : ℕ, ∫⁻ x in annulus rho R j,
        ENNReal.ofReal ((rho x)⁻¹^q) ∂mu :=
      lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, C*ENNReal.ofReal ((2:ℝ)^q*R^p)*
        ENNReal.ofReal ((1/2:ℝ)^j) := by
      exact ENNReal.tsum_le_tsum (fun j => annulus_moment mu rho hR hp hrho C growth j)
    _ = (C*ENNReal.ofReal ((2:ℝ)^q*R^p))*ENNReal.ofReal 2 := by
      rw [ENNReal.tsum_mul_left,← ENNReal.ofReal_tsum_of_nonneg
        (fun j : ℕ => show 0 ≤ (1/2:ℝ)^j by positivity)
        summable_geometric_two,tsum_geometric_two]
    _ = C*ENNReal.ofReal (((2:ℝ)^q*R^p)*2) := by
      rw [mul_assoc,← ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^q*R^p)]
    _ = C*ENNReal.ofReal ((2:ℝ)^(q+1)*R^p) := by
      congr 2
      rw [pow_succ]
      ring
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^(q+1)),← mul_assoc]

end Abstract

open FourierShell FourierTrace

/-- The actual Euclidean wave radius 2π|ξ| has polynomial ball growth.
This includes all radii below the unit frequency. -/
theorem euclidean_growth (n : ℕ) (hn : 2 ≤ n) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      Growth (volume : Measure (Euclidean n)) CriticalKernel.length n C := by
  letI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  let C := ENNReal.ofReal (Real.sqrt Real.pi^n / Real.Gamma ((n:ℝ)/2+1))
  refine ⟨C,ENNReal.ofReal_ne_top,?_⟩
  intro R hR
  have hsub : positiveBall (@CriticalKernel.length n) R ⊆ closedBall (0 : Euclidean n) R := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact (le_mul_of_one_le_left (norm_nonneg _) FourierScale.one_le_two_pi).trans hx.2
  apply (measure_mono hsub).trans
  rw [EuclideanSpace.volume_closedBall,Fintype.card_fin,
    ← ENNReal.ofReal_pow hR.le,mul_comm] <;> exact le_rfl

private theorem lattice_point_ne_zero {n : ℕ} {k : Fin n → ℤ}
    (hk : k ≠ 0) : 1 ≤ ‖LatticeCriticalKernel.point k‖ := by
  obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
    by_contra! h
    exact hk (funext h)
  have h : (1:ℤ) ≤ |k i| := by
    have := abs_pos.mpr hi
    omega
  have H := PiLp.norm_apply_le (LatticeCriticalKernel.point k) i
  exact (show 1 ≤ ‖LatticeCriticalKernel.point k i‖ from by
    change (1:ℝ) ≤ ‖(k i:ℝ)‖
    rw [Real.norm_eq_abs,← Int.cast_abs]
    exact_mod_cast h).trans H

private theorem lattice_norm_le_point {n : ℕ} (k : Fin n → ℤ) :
    ‖k‖ ≤ ‖LatticeCriticalKernel.point k‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := PiLp.norm_apply_le (LatticeCriticalKernel.point k) i
  have he : ‖k i‖ = ‖LatticeCriticalKernel.point k i‖ := by
    change ‖k i‖ = ‖(k i:ℝ)‖
    exact (Int.norm_cast_real (k i)).symm
  exact he.le.trans h

def latticeRadius {n : ℕ} (k : Fin n → ℤ) : ℝ :=
  CriticalKernel.length (LatticeCriticalKernel.point k)

/-- Counting measure on the actual nonzero Fourier lattice has the same
homogeneous ball-growth exponent. Small balls have exactly zero mass. -/
theorem periodic_growth (n : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      Growth (Measure.count : Measure (Fin (n+2) → ℤ)) latticeRadius (n+2) C := by
  obtain ⟨C,hC,hgrowth⟩ := FourierShell.lattice_growth n
  let A := C*ENNReal.ofReal ((2:ℝ)^(n+2))
  refine ⟨A,ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,?_⟩
  intro R hR
  by_cases h : 1 ≤ R
  · have sub : positiveBall (@latticeRadius (n+2)) R ⊆
        {k : Fin (n+2) → ℤ | shell k ≤ shell R} := by
      intro k hk
      apply (shell_le_iff k (shell R)).mpr
      have hlen : ‖LatticeCriticalKernel.point k‖ ≤ latticeRadius k :=
        le_mul_of_one_le_left (norm_nonneg _) FourierScale.one_le_two_pi
      have hR' : R ≤ radius (shell R) := by
        simpa [Real.norm_eq_abs,abs_of_nonneg hR.le] using (shell_le_iff R _).mp le_rfl
      exact (lattice_norm_le_point k).trans (hlen.trans (hk.2.trans hR'))
    have hr : radius (shell R) ≤ 2*R := by
      simpa [Real.norm_eq_abs,abs_of_nonneg hR.le,max_eq_right h] using radius_le R
    calc
      _ ≤ C*shellEnergy (n+2) (shell R) := (measure_mono sub).trans (hgrowth _)
      _ ≤ C*ENNReal.ofReal ((2*R)^(n+2)) := by
        unfold shellEnergy
        exact mul_le_mul_right
          (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (radius_pos _).le hr _)) C
      _ = _ := by
        rw [mul_pow,ENNReal.ofReal_mul (by positivity : 0≤(2:ℝ)^(n+2))]
        exact (mul_assoc _ _ _).symm
  · have empty : positiveBall (@latticeRadius (n+2)) R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hk0 : k ≠ 0 := by
        intro he
        subst k
        simpa [latticeRadius,CriticalKernel.length] using hk.1
      have hlen : ‖LatticeCriticalKernel.point k‖ ≤ latticeRadius k :=
        le_mul_of_one_le_left (norm_nonneg _) FourierScale.one_le_two_pi
      exact h ((lattice_point_ne_zero hk0).trans (hlen.trans hk.2))
    rw [empty,measure_empty]
    exact zero_le

#check @inverse_moment_bound
#check @euclidean_growth
#check @periodic_growth
end
end AttackOnStokes.Bridges.O3RadialMoments
