import Ramanujanse.Spine.TJGeometricToeplitz
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
TJ01--TJ02: exact finite Satake normalization, radial concavity, and
rank-independent arithmetic Toeplitz coercivity. The two-sided local
quarter bounds and the determinant normalization are explicit
structural/radial premises of a Satake packet. Actual automorphic
coverage and contragredient realization are not encoded by RSFamily.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

open Set
open RamanujansPackage LanglandsAssembly.PoissonLelongTopLevel
open scoped BigOperators

namespace Ramanujanse
noncomputable section

def tjRadialGap (x : ℝ) : ℝ := (1 - Real.exp (-x)) / (1 + Real.exp (-x))

theorem TJ_RADIAL_HAS_DERIV (x : ℝ) :
    HasDerivAt tjRadialGap (2 * Real.exp (-x) / (1 + Real.exp (-x)) ^ 2) x := by
  have he : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
    have hn : HasDerivAt (fun y : ℝ => -y) (-1) x := hasDerivAt_neg' x
    simpa only [mul_neg, mul_one] using hn.exp
  have hd : (1 + Real.exp (-x)) ≠ 0 := by positivity
  have h := (he.const_sub 1).fun_div (he.const_add 1) hd
  change HasDerivAt (fun y : ℝ => (1 - Real.exp (-y)) /
    (1 + Real.exp (-y))) _ x
  refine h.congr_deriv ?_
  simp only [neg_neg] <;> ring

theorem TJ_RADIAL_CONCAVE : ConcaveOn ℝ (Ici (0 : ℝ)) tjRadialGap := by
  have hf : Differentiable ℝ tjRadialGap := fun x => (TJ_RADIAL_HAS_DERIV x).differentiableAt
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici (0 : ℝ))
    hf.continuous.continuousOn hf.differentiableOn
  intro x hx y hy hxy
  rw [(TJ_RADIAL_HAS_DERIV x).deriv, (TJ_RADIAL_HAS_DERIV y).deriv]
  let r := Real.exp (-x)
  let s := Real.exp (-y)
  have hx0 : 0 ≤ x := interior_subset hx
  have hy0 : 0 ≤ y := interior_subset hy
  have hr : 0 < r := Real.exp_pos _
  have hs : 0 < s := Real.exp_pos _
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx0)
  have hs1 : s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy0)
  have hsr : s ≤ r := Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hrs : r * s ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hr1 hs1 hs.le zero_le_one
  change 2*s/(1+s)^2 ≤ 2*r/(1+r)^2
  have hds : 0 < (1+s)^2 := pow_pos (add_pos zero_lt_one hs) 2
  have hdr : 0 < (1+r)^2 := pow_pos (add_pos zero_lt_one hr) 2
  apply (div_le_div_iff₀ hds hdr).mpr
  apply sub_nonneg.mp
  calc
    2*r*(1+s)^2 - 2*s*(1+r)^2 = 2*(r-s)*(1-r*s) := by ring
    _ ≥ 0 := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hsr))
      (sub_nonneg.mpr hrs)

theorem TJ_RADIAL_CHORD (L x : ℝ) (hL : 0 < L) (hx : 0 ≤ x) (hxL : x ≤ L) :
    (x/L) * tjRadialGap L ≤ tjRadialGap x := by
  have hb : 0 ≤ x/L := div_nonneg hx hL.le
  have hb1 : x/L ≤ 1 := (div_le_iff₀ hL).mpr (by simpa using hxL)
  have he : (1-x/L)+x/L = 1 := by ring
  have hh := TJ_RADIAL_CONCAVE.2 (show (0:ℝ) ∈ Ici (0:ℝ) by simp)
    (show L ∈ Ici (0:ℝ) from hL.le) (sub_nonneg.mpr hb1) hb he
  have h0 : tjRadialGap 0 = 0 := by simp [tjRadialGap]
  have hx' : (1-x/L) • (0:ℝ) + (x/L) • L = x := by
    simp only [smul_eq_mul, mul_zero, zero_add]
    field_simp [hL.ne'] <;> ring
  rw [hx', h0] at hh
  simpa only [smul_zero, smul_eq_mul, mul_zero, zero_add] using hh

theorem TJ_RADIAL_LOG (p : ℝ) (hp : 0 < p) :
    tjRadialGap (Real.log p) = (p-1)/(p+1) := by
  unfold tjRadialGap
  rw [Real.exp_neg, Real.exp_log hp]
  have h1 : 1 + p⁻¹ ≠ 0 := by positivity
  have h2 : p + 1 ≠ 0 := by positivity
  field_simp [hp.ne', h1, h2] <;> ring

def tjBeta (S : SatakeDatum) (i : Fin S.rank) : ℂ :=
  (Real.exp (-(Real.log S.q / 4)) : ℂ) * S.alpha i

def tjDepth (S : SatakeDatum) (i : Fin S.rank) : ℝ :=
  Real.log S.q / 4 - Real.log ‖S.alpha i‖

def tjPair (S : SatakeDatum) (i j : Fin S.rank) : ℂ :=
  tjBeta S i * (starRingEnd ℂ) (tjBeta S j)

def tjQuarterUpper (S : SatakeDatum) : Prop :=
  ∀ i : Fin S.rank, ‖S.alpha i‖ ≤ Real.exp (Real.log S.q / 4)

def tjQuarterDual (S : SatakeDatum) : Prop :=
  ∀ i : Fin S.rank, Real.exp (-(Real.log S.q / 4)) ≤ ‖S.alpha i‖

def tjUnitCentral (S : SatakeDatum) : Prop :=
  (∏ i : Fin S.rank, ‖S.alpha i‖) = 1

theorem TJ_DEPTH_RANGE (S : SatakeDatum) (hu : tjQuarterUpper S)
    (hd : tjQuarterDual S) (i : Fin S.rank) :
    0 ≤ tjDepth S i ∧ tjDepth S i ≤ Real.log S.q / 2 := by
  have hi : 0 < ‖S.alpha i‖ := norm_pos_iff.mpr (S.alpha_ne_zero i)
  have hlo := Real.log_le_log (Real.exp_pos (-(Real.log S.q / 4))) (hd i)
  have hup := Real.log_le_log hi (hu i)
  rw [Real.log_exp] at hlo hup
  unfold tjDepth
  constructor <;> linarith only [hlo, hup]

theorem TJ_DEPTH_SUM (S : SatakeDatum) (hc : tjUnitCentral S) :
    (∑ i : Fin S.rank, tjDepth S i) = (S.rank : ℝ) * Real.log S.q / 4 := by
  have hn : ∀ i ∈ (Finset.univ : Finset (Fin S.rank)), ‖S.alpha i‖ ≠ 0 :=
    fun i _ => (norm_pos_iff.mpr (S.alpha_ne_zero i)).ne'
  have hlog := Real.log_prod hn
  have hprod : (∏ i : Fin S.rank, ‖S.alpha i‖) = 1 := hc
  rw [hprod, Real.log_one] at hlog
  have hlogzero : (∑ i : Fin S.rank, Real.log ‖S.alpha i‖) = 0 :=
    hlog.symm
  unfold tjDepth
  rw [Finset.sum_sub_distrib, hlogzero]
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, sub_zero] <;> ring

theorem TJ_PAIR_DEPTH_SUM (S : SatakeDatum) (hc : tjUnitCentral S) :
    (∑ i : Fin S.rank, ∑ j : Fin S.rank, (tjDepth S i + tjDepth S j)) =
      (S.rank : ℝ)^2 * Real.log S.q / 2 := by
  calc
    (∑ i : Fin S.rank, ∑ j : Fin S.rank, (tjDepth S i + tjDepth S j)) =
        ∑ i : Fin S.rank, ((S.rank : ℝ) * tjDepth S i +
          ∑ j : Fin S.rank, tjDepth S j) := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_fin]
    _ = (S.rank : ℝ) * (∑ i : Fin S.rank, tjDepth S i) +
        (S.rank : ℝ) * (∑ j : Fin S.rank, tjDepth S j) := by
      rw [Finset.sum_add_distrib]
      have hfirst :
          (∑ i : Fin S.rank, (S.rank : ℝ) * tjDepth S i) =
            (S.rank : ℝ) * (∑ i : Fin S.rank, tjDepth S i) := by
        simp only [Finset.mul_sum]
      rw [hfirst]
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    _ = _ := by rw [TJ_DEPTH_SUM S hc] <;> ring

theorem TJ_BETA_NORM (S : SatakeDatum) (i : Fin S.rank) :
    ‖tjBeta S i‖ = Real.exp (-(tjDepth S i)) := by
  have hi : 0 < ‖S.alpha i‖ := norm_pos_iff.mpr (S.alpha_ne_zero i)
  calc
    ‖tjBeta S i‖ = Real.exp (-(Real.log S.q/4)) * ‖S.alpha i‖ := by
      unfold tjBeta
      rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
    _ = Real.exp (-(Real.log S.q/4)) * Real.exp (Real.log ‖S.alpha i‖) := by
      rw [Real.exp_log hi]
    _ = _ := by rw [← Real.exp_add]; congr 1; unfold tjDepth; ring

theorem TJ_PAIR_NORM (S : SatakeDatum) (i j : Fin S.rank) :
    ‖tjPair S i j‖ = Real.exp (-(tjDepth S i + tjDepth S j)) := by
  unfold tjPair
  rw [norm_mul, Complex.norm_conj, TJ_BETA_NORM, TJ_BETA_NORM, ← Real.exp_add]
  congr 1 <;> ring

/-- Average of the literal pair-kernel quadratic forms, with normalization
by the square of the packet rank. It is the quadratic form of the
average Toeplitz matrix, by finite sum linearity. -/
def tjArithmeticForm (S : SatakeDatum) (rho : ℝ) (m : ℕ) (a : ℕ → ℂ) : ℝ :=
  (∑ i : Fin S.rank, ∑ j : Fin S.rank,
    tjGeometricForm ((rho : ℂ) * tjPair S i j) m a) / (S.rank : ℝ)^2

/-- The nonnegative-index Fourier moments of the averaged kernel equal
the normalized squared power trace of beta. This is the exact
Rankin--Selberg local normalization, not an arbitrary positive matrix. -/
theorem TJ_PAIR_POWER_TRACE (S : SatakeDatum) (k : ℕ) :
    (∑ i : Fin S.rank, ∑ j : Fin S.rank, (tjPair S i j)^k) =
      ((∑ i : Fin S.rank, (tjBeta S i)^k) *
        (starRingEnd ℂ) (∑ j : Fin S.rank, (tjBeta S j)^k)) := by
  calc
    (∑ i : Fin S.rank, ∑ j : Fin S.rank, (tjPair S i j)^k) =
        ∑ i : Fin S.rank, ∑ j : Fin S.rank,
          (tjBeta S i)^k * (starRingEnd ℂ) ((tjBeta S j)^k) := by
      simp only [tjPair, mul_pow, map_pow]
    _ = _ := by
      rw [map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]

theorem TJ_PAIR_MOMENT_REAL (S : SatakeDatum) (k : ℕ) :
    ((∑ i : Fin S.rank, ∑ j : Fin S.rank, (tjPair S i j)^k).re) =
      ‖∑ i : Fin S.rank, (tjBeta S i)^k‖^2 := by
  rw [TJ_PAIR_POWER_TRACE, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- The full prime-dependent lower gap from the two-sided quarter bound
and the actual unit central-character identity. -/
theorem TJ_ARITHMETIC_PRIME_GAP (S : SatakeDatum)
    (hu : tjQuarterUpper S) (hd : tjQuarterDual S) (hc : tjUnitCentral S)
    (m : ℕ) (a : ℕ → ℂ) :
    (S.q - 1)/(2*(S.q+1)) * tjEnergy m a ≤ tjArithmeticForm S 1 m a := by
  let L : ℝ := Real.log S.q
  let E : ℝ := tjEnergy m a
  let B : ℝ := tjRadialGap L / L * E
  have hL : 0 < L := Real.log_pos S.q_gt_one
  have hp : 0 < S.q := zero_lt_one.trans S.q_gt_one
  have hE : 0 ≤ E := TJ_ENERGY_NONNEG m a
  have hrank : 0 < (S.rank : ℝ) := by exact_mod_cast S.rank_pos
  have hrank2 : 0 < (S.rank : ℝ)^2 := pow_pos hrank 2
  have hpair (i j : Fin S.rank) :
      (tjDepth S i + tjDepth S j)*B ≤ tjGeometricForm (tjPair S i j) m a := by
    have hi := TJ_DEPTH_RANGE S hu hd i
    have hj := TJ_DEPTH_RANGE S hu hd j
    have hx : 0 ≤ tjDepth S i + tjDepth S j := add_nonneg hi.1 hj.1
    have hxL : tjDepth S i + tjDepth S j ≤ L := by
      dsimp only [L]
      linarith only [hi.2, hj.2]
    have hn : ‖tjPair S i j‖ ≤ 1 := by
      rw [TJ_PAIR_NORM]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
    have hgeom := TJ_GEOMETRIC_CLOSED_DISK_LOWER (tjPair S i j) hn m a
    rw [TJ_PAIR_NORM] at hgeom
    have hchord := mul_le_mul_of_nonneg_right
      (TJ_RADIAL_CHORD L (tjDepth S i + tjDepth S j) hL hx hxL) hE
    calc
      _ = ((tjDepth S i + tjDepth S j)/L)*tjRadialGap L*E := by
        dsimp only [B]; ring
      _ ≤ tjRadialGap (tjDepth S i + tjDepth S j)*E := hchord
      _ ≤ _ := hgeom
  have hsum : (∑ i : Fin S.rank, ∑ j : Fin S.rank,
      (tjDepth S i + tjDepth S j)*B) ≤
      ∑ i : Fin S.rank, ∑ j : Fin S.rank, tjGeometricForm (tjPair S i j) m a :=
    Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair i j))
  have hfactor :
      (∑ i : Fin S.rank, ∑ j : Fin S.rank, (tjDepth S i + tjDepth S j)*B) =
        (∑ i : Fin S.rank, ∑ j : Fin S.rank, (tjDepth S i + tjDepth S j))*B := by
    simp only [Finset.sum_mul]
  rw [hfactor, TJ_PAIR_DEPTH_SUM S hc] at hsum
  have hform : tjArithmeticForm S 1 m a =
      (∑ i : Fin S.rank, ∑ j : Fin S.rank, tjGeometricForm (tjPair S i j) m a) /
        (S.rank : ℝ)^2 := by simp [tjArithmeticForm]
  rw [hform]
  apply (le_div_iff₀ hrank2).mpr
  calc
    (S.q-1)/(2*(S.q+1))*tjEnergy m a * (S.rank : ℝ)^2 =
      ((S.rank : ℝ)^2 * Real.log S.q/2)*B := by
        dsimp only [B, L, E]
        rw [TJ_RADIAL_LOG S.q hp]
        have hq : S.q+1 ≠ 0 := by positivity
        have hln : Real.log S.q ≠ 0 := hL.ne'
        field_simp [hq, hln] <;> ring
    _ ≤ _ := hsum

theorem TJ_ARITHMETIC_UNIFORM_GAP (S : SatakeDatum) (hq : 2 ≤ S.q)
    (hu : tjQuarterUpper S) (hd : tjQuarterDual S) (hc : tjUnitCentral S)
    (m : ℕ) (a : ℕ → ℂ) :
    (1/6 : ℝ) * tjEnergy m a ≤ tjArithmeticForm S 1 m a := by
  have h : (1/6 : ℝ) ≤ (S.q-1)/(2*(S.q+1)) := by
    have hden : 0 < 2*(S.q+1) := by linarith only [hq]
    apply (le_div_iff₀ hden).mpr
    linarith only [hq]
  exact (mul_le_mul_of_nonneg_right h (TJ_ENERGY_NONNEG m a)).trans
    (TJ_ARITHMETIC_PRIME_GAP S hu hd hc m a)

/-- Half-radius smoothing gives a stronger universal lower constant 1/3
and upper constant 3, using only the two-sided local quarter bounds. -/
theorem TJ_ARITHMETIC_HALF_SMOOTHED_BOUNDS (S : SatakeDatum)
    (hu : tjQuarterUpper S) (hd : tjQuarterDual S)
    (m : ℕ) (a : ℕ → ℂ) :
    (1/3 : ℝ)*tjEnergy m a ≤ tjArithmeticForm S (1/2) m a ∧
      tjArithmeticForm S (1/2) m a ≤ 3*tjEnergy m a := by
  have hE := TJ_ENERGY_NONNEG m a
  have hn : 0 < (S.rank : ℝ)^2 := by
    have hr : 0 < (S.rank : ℝ) := by exact_mod_cast S.rank_pos
    positivity
  have hpair (i j : Fin S.rank) :
      (1/3 : ℝ)*tjEnergy m a ≤ tjGeometricForm (((1/2 : ℝ) : ℂ)*tjPair S i j) m a ∧
      tjGeometricForm (((1/2 : ℝ) : ℂ)*tjPair S i j) m a ≤ 3*tjEnergy m a := by
    let w : ℂ := ((1/2 : ℝ) : ℂ)*tjPair S i j
    have hnorm : ‖tjPair S i j‖ ≤ 1 := by
      rw [TJ_PAIR_NORM]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (add_nonneg (TJ_DEPTH_RANGE S hu hd i).1 (TJ_DEPTH_RANGE S hu hd j).1))
    have hw : ‖w‖ ≤ 1/2 := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith only [hnorm]
    have hb := TJ_GEOMETRIC_INTERIOR_BOUNDS w (hw.trans_lt (by norm_num)) m a
    have hl : (1/3 : ℝ) ≤ (1-‖w‖)/(1+‖w‖) := by
      have hden : 0 < 1+‖w‖ := add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _)
      apply (le_div_iff₀ hden).mpr
      linarith only [hw]
    have hr : (1+‖w‖)/(1-‖w‖) ≤ 3 := by
      apply (div_le_iff₀ (by linarith only [hw] : 0 < 1-‖w‖)).mpr
      linarith only [hw]
    exact ⟨(mul_le_mul_of_nonneg_right hl hE).trans hb.1,
      hb.2.trans (mul_le_mul_of_nonneg_right hr hE)⟩
  have hl : (∑ i : Fin S.rank, ∑ j : Fin S.rank, (1/3 : ℝ)*tjEnergy m a) ≤
      ∑ i : Fin S.rank, ∑ j : Fin S.rank,
        tjGeometricForm (((1/2 : ℝ) : ℂ)*tjPair S i j) m a := by
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (hpair i j).1))
  have hr : (∑ i : Fin S.rank, ∑ j : Fin S.rank,
        tjGeometricForm (((1/2 : ℝ) : ℂ)*tjPair S i j) m a) ≤
      ∑ i : Fin S.rank, ∑ j : Fin S.rank, 3*tjEnergy m a := by
    exact Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (hpair i j).2))
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin] at hl hr
  unfold tjArithmeticForm
  constructor
  · apply (le_div_iff₀ hn).mpr
    nlinarith only [hl]
  · apply (div_le_iff₀ hn).mpr
    nlinarith only [hr]

/-- This family-level receiver keeps genuine structural readouts explicit.
No inhabitant for the actual universal automorphic realization is claimed. -/
theorem TJ_FAMILY_UNIFORM_GAP (F : RSFamily)
    (hdual : ∀ pi v, tjQuarterDual (F.satake pi v))
    (hcentral : ∀ pi v, tjUnitCentral (F.satake pi v))
    (hR : RAMANUJAN_1_4 F) :
    ∀ pi v m a, (1/6 : ℝ) * tjEnergy m a ≤ tjArithmeticForm (F.satake pi v) 1 m a := by
  intro pi v m a
  have hq : 2 ≤ (F.satake pi v).q := by
    rw [F.residue_eq pi v]
    exact_mod_cast (F.prime_isPrime pi v).two_le
  exact TJ_ARITHMETIC_UNIFORM_GAP (F.satake pi v) hq
    (hR pi v) (hdual pi v) (hcentral pi v) m a

end
end Ramanujanse
