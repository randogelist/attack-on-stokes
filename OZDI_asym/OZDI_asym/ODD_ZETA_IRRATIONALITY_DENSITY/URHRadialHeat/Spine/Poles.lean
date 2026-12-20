import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Dilation and residues for the four-dimensional heat transform

Sections 101.5–102.1. The source variable is centered at 1/2.
The residue statement is local. It takes the source limit as a hypothesis
and handles finite collisions without a contour or an infinite summation.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.RadialHeat

open Filter Topology

/-- Position in the Laplace plane of a centered zero at `z`. -/
def pole (j : ℕ) (z : ℂ) : ℂ := z / ((j : ℂ) - z)

theorem pole_re (j : ℕ) (z : ℂ) :
    (pole j z).re =
      ((j : ℝ) * z.re - Complex.normSq z) / Complex.normSq ((j : ℂ) - z) := by
  rw [pole, Complex.div_re, ← add_div, Complex.sub_re, Complex.sub_im,
    Complex.natCast_re, Complex.natCast_im, Complex.normSq_apply z]
  ring

/-- This also covers the degenerate denominator under Lean's division convention. -/
theorem pole_re_pos_iff (j : ℕ) (z : ℂ) :
    0 < (pole j z).re ↔ Complex.normSq z < (j : ℝ) * z.re := by
  rw [pole_re]
  by_cases h : (j : ℂ) - z = 0
  · rw [← sub_eq_zero.mp h]
    simp [Complex.normSq_natCast]
  · rw [lt_div_iff₀ (Complex.normSq_pos.mpr h), zero_mul, sub_pos]

theorem detected_iff (z : ℂ) :
    (∃ j : ℕ, 1 ≤ j ∧ 0 < (pole j z).re) ↔ 0 < z.re := by
  constructor
  · rintro ⟨j, _, hj⟩
    have hp := (Complex.normSq_nonneg z).trans_lt ((pole_re_pos_iff j z).mp hj)
    exact lt_of_not_ge fun hn =>
      hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) hn)
  · intro hz
    obtain ⟨j, hj⟩ := exists_nat_gt (Complex.normSq z / z.re)
    have hpos : 0 < j := by
      exact_mod_cast (div_nonneg (Complex.normSq_nonneg z) hz.le).trans_lt hj
    exact ⟨j, hpos, (pole_re_pos_iff j z).mpr ((div_lt_iff₀ hz).mp hj)⟩

/-- The dilation `j g(s)` with `g(s) = s / (1 + s)`. -/
def dilate (j : ℕ) (s : ℂ) : ℂ := (j : ℂ) * s / (1 + s)

variable {j : ℕ} {z s : ℂ}

theorem one_add_pole (hz : (j : ℂ) - z ≠ 0) :
    1 + pole j z = (j : ℂ) / ((j : ℂ) - z) := by
  unfold pole
  field_simp [hz] <;> ring

theorem dilate_sub (hz : (j : ℂ) - z ≠ 0) (hs : 1 + s ≠ 0) :
    dilate j s - z = ((j : ℂ) - z) * (s - pole j z) / (1 + s) := by
  unfold dilate pole
  field_simp [hz, hs] <;> ring

theorem pole_regular (hj : 1 ≤ j) (hz : (j : ℂ) - z ≠ 0) :
    1 + pole j z ≠ 0 := by
  rw [one_add_pole hz]
  exact div_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hj)) hz

theorem dilate_pole (hj : 1 ≤ j) (hz : (j : ℂ) - z ≠ 0) :
    dilate j (pole j z) = z := by
  apply sub_eq_zero.mp
  rw [dilate_sub hz (pole_regular hj hz), sub_self, mul_zero, zero_div]

/-- The dimension-four Jacobian cancels the scale of the simple pole. -/
theorem normalized_multiplier (hz : (j : ℂ) - z ≠ 0) (hs : 1 + s ≠ 0) :
    (1 + pole j z) / (1 + s) * (dilate j s - z) =
      (s - pole j z) * ((j : ℂ) / (1 + s) ^ 2) := by
  rw [dilate_sub hz hs, one_add_pole hz]
  field_simp [hz, hs] <;> ring

theorem dilate_punctured (hj : 1 ≤ j) (hz : (j : ℂ) - z ≠ 0) :
    Tendsto (dilate j) (𝓝[≠] (pole j z)) (𝓝[≠] z) := by
  have hid : Tendsto (fun s : ℂ => s) (𝓝[≠] (pole j z)) (𝓝 (pole j z)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun s : ℂ => 1 + s) (𝓝[≠] (pole j z)) (𝓝 (1 + pole j z)) :=
    (tendsto_const_nhds (x := (1 : ℂ))).add hid
  have hp := pole_regular hj hz
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h := ((tendsto_const_nhds (x := (j : ℂ))).mul hid).div hden hp
    change Tendsto (dilate j) (𝓝[≠] (pole j z)) (𝓝 (dilate j (pole j z))) at h
    rwa [dilate_pole hj hz] at h
  · filter_upwards [hden.eventually (eventually_ne_nhds hp),
      eventually_mem_nhdsWithin] with s hs hne
    change s ≠ pole j z at hne
    change dilate j s ≠ z
    apply sub_ne_zero.mp
    rw [dilate_sub hz hs]
    exact div_ne_zero (mul_ne_zero hz (sub_ne_zero.mpr hne)) hs

/-- One complete summand on the right of (101.5), with its dyadic weight. -/
def transformedTerm (D : ℂ → ℂ) (j : ℕ) (s : ℂ) : ℂ :=
  ((j : ℂ) / (1 + s) ^ 2 * D (dilate j s)) / 2 ^ j

/-- A source residue `a` contributes exactly `a / 2^j` at its image. -/
theorem transformed_residue {D : ℂ → ℂ} {a : ℂ} (hj : 1 ≤ j)
    (hz : (j : ℂ) - z ≠ 0)
    (hD : Tendsto (fun u => (u - z) * D u) (𝓝[≠] z) (𝓝 a)) :
    Tendsto (fun s => (s - pole j z) * transformedTerm D j s)
      (𝓝[≠] (pole j z)) (𝓝 (a / 2 ^ j)) := by
  have hid : Tendsto (fun s : ℂ => s) (𝓝[≠] (pole j z)) (𝓝 (pole j z)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun s : ℂ => 1 + s) (𝓝[≠] (pole j z)) (𝓝 (1 + pole j z)) :=
    (tendsto_const_nhds (x := (1 : ℂ))).add hid
  have hp := pole_regular hj hz
  have hratio := (tendsto_const_nhds (x := 1 + pole j z)).div hden hp
  rw [div_self hp] at hratio
  have h := (hratio.mul (hD.comp (dilate_punctured hj hz))).div_const ((2 : ℂ) ^ j)
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hden.eventually (eventually_ne_nhds hp)] with s hs
  change ((1 + pole j z) / (1 + s) * ((dilate j s - z) * D (dilate j s))) / 2 ^ j =
    (s - pole j z) * transformedTerm D j s
  rw [← mul_assoc, normalized_multiplier hz hs]
  unfold transformedTerm
  ring

/-- Coincident transformed poles in a nonempty finite family contribute a
strictly negative total residue. The regular remainder is a separate issue. -/
theorem collision_residue (D : ℂ → ℂ) (I : Finset ℕ) (w : ℂ)
    (zeroAt : ℕ → ℂ) (m : ℕ → ℕ) (hI : I.Nonempty)
    (hj : ∀ j ∈ I, 1 ≤ j) (hm : ∀ j ∈ I, 0 < m j)
    (hz : ∀ j ∈ I, (j : ℂ) - zeroAt j ≠ 0)
    (hw : ∀ j ∈ I, pole j (zeroAt j) = w)
    (hD : ∀ j ∈ I, Tendsto (fun u => (u - zeroAt j) * D u)
      (𝓝[≠] (zeroAt j)) (𝓝 (-(m j : ℂ)))) :
    0 < (∑ j ∈ I, (m j : ℝ) / 2 ^ j) ∧
    Tendsto (fun s => (s - w) * ∑ j ∈ I, transformedTerm D j s) (𝓝[≠] w)
      (𝓝 (-((∑ j ∈ I, (m j : ℝ) / 2 ^ j) : ℂ))) := by
  constructor
  · exact Finset.sum_pos (fun j he =>
      div_pos (Nat.cast_pos.mpr (hm j he)) (pow_pos zero_lt_two _)) hI
  · have h := tendsto_finsetSum
      (f := fun j s => (s - w) * transformedTerm D j s)
      (a := fun j => -(m j : ℂ) / 2 ^ j) (x := 𝓝[≠] w) I (by
        intro j he
        rw [← hw j he]
        exact transformed_residue (hj j he) (hz j he) (hD j he))
    simp only [Complex.ofReal_sum, Complex.ofReal_div, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_ofNat, ← Finset.sum_neg_distrib, ← neg_div]
    exact h.congr (fun s =>
      (Finset.mul_sum I (fun j => transformedTerm D j s) (s - w)).symm)

end Secondgen.Admission.OddURH.RadialHeat

end
