import Spine.Bridges.DimensionalGGHMMSM
import Spine.Bridges.O5_DyadicSpectralVolume
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Measure.Count

/-! # Native periodic spectral volume

Count lattice modes in the actual radius 2*pi*|k|. Each coordinate
is bounded by the Euclidean norm. Nonzero modes have radius at least
2*pi; hence the integer box estimate is homogeneous even at small
positive radii. The previous dyadic inverse-weight theorem then
specializes to this counting measure without an infrared assumption.

This is source preparation. No compiler pass is asserted.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

def latticeRadius (d : ℕ) (k : Fin d → ℤ) : ℝ :=
  2*Real.pi*‖latticeVector d k‖

theorem latticeRadius_nonneg (d : ℕ) (k : Fin d → ℤ) :
    0 ≤ latticeRadius d k := by
  unfold latticeRadius
  positivity

theorem latticeRadius_zero (d : ℕ) : latticeRadius d 0 = 0 := by
  have he : latticeVector d (0 : Fin d → ℤ) = 0 := by
    apply PiLp.ext
    intro i
    simp [latticeVector]
  simp [latticeRadius,he]

theorem latticeRadius_measurable (d : ℕ) : Measurable (latticeRadius d) :=
  Measurable.of_discrete

theorem latticeCoordinate_abs_le (d : ℕ) (k : Fin d → ℤ) (i : Fin d) :
    |(k i : ℝ)| ≤ ‖latticeVector d k‖ := by
  classical
  have H := PiLp.norm_sq_eq_of_L2 (fun _ : Fin d => ℝ) (latticeVector d k)
  have he : ‖latticeVector d k‖^2 = ∑ j : Fin d, |(k j : ℝ)|^2 := by
    simpa only [latticeVector,PiLp.toLp_apply,Real.norm_eq_abs] using H
  have h := Finset.single_le_sum
    (f:=fun j : Fin d => |(k j : ℝ)|^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [← he] at h
  nlinarith [abs_nonneg (k i : ℝ),norm_nonneg (latticeVector d k)]

/-- Nonzero integer vectors have Euclidean length at least one.
This includes the d=1 case; no dimension-specific counting is used. -/
theorem latticeRadius_ge_nonzero (d : ℕ) (k : Fin d → ℤ) (hk : k ≠ 0) :
    2*Real.pi ≤ latticeRadius d k := by
  have hi : ∃ i : Fin d,k i ≠ 0 := by
    by_contra! h
    apply hk
    funext i
    exact h i
  obtain ⟨i,hi⟩ := hi
  have hcoord : (1:ℝ) ≤ |(k i : ℝ)| := by
    have hz : k i ≤ -1 ∨ 1 ≤ k i := by omega
    rcases hz with h | h
    · have h' : (k i : ℝ) ≤ -1 := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith : (k i : ℝ) ≤ 0)]
      linarith
    · have h' : (1:ℝ) ≤ (k i : ℝ) := by exact_mod_cast h
      rw [abs_of_nonneg (by linarith : 0 ≤ (k i : ℝ))]
      exact h'
  have hn := hcoord.trans (latticeCoordinate_abs_le d k i)
  unfold latticeRadius
  calc
    _ = (2*Real.pi)*1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hn (by positivity)

/-- Use the finite product of integer intervals, not a heuristic
asymptotic lattice-volume formula. -/
def latticeBox (d : ℕ) (a : ℤ) : Finset (Fin d → ℤ) := by
  classical
  exact Finset.univ.image (fun z : Fin d → Set.Icc (-a) a => fun i => (z i : ℤ))

theorem latticeBox_contains (d : ℕ) (a : ℤ) (k : Fin d → ℤ)
    (hk : ∀ i,-a ≤ k i ∧ k i ≤ a) : k ∈ latticeBox d a := by
  classical
  unfold latticeBox
  exact Finset.mem_image.mpr
    ⟨fun i => ⟨k i,hk i⟩,Finset.mem_univ _,rfl⟩

theorem latticeBox_card_le (d : ℕ) (a : ℤ) (ha : 0 ≤ a) :
    ((latticeBox d a).card : ℝ) ≤ (2*(a:ℝ)+1)^d := by
  classical
  have hc : (Fintype.card (Set.Icc (-a) a) : ℤ) = a+1-(-a) :=
    Int.card_fintype_Icc_of_le (by omega)
  have hc' : (Fintype.card (Set.Icc (-a) a) : ℝ) = 2*(a:ℝ)+1 := by
    exact_mod_cast (show (Fintype.card (Set.Icc (-a) a) : ℤ) = 2*a+1 by omega)
  have h : (latticeBox d a).card ≤ Fintype.card (Fin d → Set.Icc (-a) a) := by
    unfold latticeBox
    exact Finset.card_image_le.trans_eq Finset.card_univ
  calc
    _ ≤ (Fintype.card (Fin d → Set.Icc (-a) a) : ℝ) := by exact_mod_cast h
    _ = _ := by
      simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,hc']

/-- Native lattice low-frequency growth at every R>0, with the
explicit constant (3/(2*pi))^d. Small R is empty because k=0 has
been excluded in lowFrequency. -/
theorem lattice_lowFrequency_growth (d : ℕ) :
    ∀ R > 0,
      (Measure.count : Measure (Fin d → ℤ)) (lowFrequency (latticeRadius d) R) ≤
        ENNReal.ofReal ((3/(2*Real.pi))^d) * (ENNReal.ofReal R)^d := by
  classical
  intro R hR
  let Q : ℝ := R/(2*Real.pi)
  have hπ : 0 < 2*Real.pi := by positivity
  by_cases hsmall : R < 2*Real.pi
  · have he : lowFrequency (latticeRadius d) R = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro k hk
      have hk0 : k ≠ 0 := by
        intro h
        subst k
        exact (lt_irrefl (0:ℝ)) (by simpa only [latticeRadius_zero] using hk.1)
      exact (not_le_of_gt hsmall) ((latticeRadius_ge_nonzero d k hk0).trans hk.2)
    rw [he,measure_empty]
    exact zero_le
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    apply (le_div_iff₀ hπ).2
    simpa only [one_mul] using le_of_not_gt hsmall
  let a : ℤ := ⌊Q⌋
  have ha : 0 ≤ a := Int.floor_nonneg.mpr (zero_le_one.trans hQ)
  have hs : lowFrequency (latticeRadius d) R ⊆ (latticeBox d a : Set (Fin d → ℤ)) := by
    intro k hk
    have hn : ‖latticeVector d k‖ ≤ Q := by
      dsimp [Q]
      apply (le_div_iff₀ hπ).2
      simpa only [latticeRadius,mul_comm] using hk.2
    apply latticeBox_contains d a k
    intro i
    have hi := (latticeCoordinate_abs_le d k i).trans hn
    have hupper : (k i : ℝ) ≤ Q := (le_abs_self _).trans hi
    have hlower : (-(k i) : ℤ) ≤ a := by
      apply Int.le_floor.mpr
      push_cast
      exact (neg_le_abs _).trans hi
    exact ⟨by omega,Int.le_floor.mpr hupper⟩
  have hc : 2*(a:ℝ)+1 ≤ 3*Q := by
    have hf : (a:ℝ) ≤ Q := Int.floor_le _
    linarith
  calc
    _ ≤ Measure.count (latticeBox d a : Set (Fin d → ℤ)) := measure_mono hs
    _ = (latticeBox d a).card := Measure.count_apply_finset _
    _ ≤ ENNReal.ofReal ((3*Q)^d) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal ((latticeBox_card_le d a ha).trans
        (pow_le_pow_left₀ (by positivity) hc d))
    _ = _ := by
      have he : 3*Q = (3/(2*Real.pi))*R := by dsimp [Q]; ring
      rw [he,mul_pow,ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow hR.le]

theorem lattice_lowFrequency_finite (d : ℕ) (R : ℝ) (hR : 0 < R) :
    (lowFrequency (latticeRadius d) R).Finite := by
  have H := (lattice_lowFrequency_growth d R hR).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  exact Measure.count_apply_lt_top.mp H

/-- This is the actual periodic low-frequency inverse-weight
bound needed by the Fourier--Sobolev proof. -/
theorem lattice_weighted_lowFrequency_lt_top (d m : ℕ) (hm : m < d)
    {R : ℝ} (hR : 0 < R) :
    (∫⁻ k in lowFrequency (latticeRadius d) R,
      ENNReal.ofReal (((latticeRadius d k)^m)⁻¹)
      ∂(Measure.count : Measure (Fin d → ℤ))) < ⊤ :=
  weighted_lowFrequency_lt_top Measure.count (latticeRadius d)
    (latticeRadius_measurable d) d m hm
    (ENNReal.ofReal ((3/(2*Real.pi))^d)) ENNReal.ofReal_lt_top
    (lattice_lowFrequency_growth d) hR

#check @lattice_lowFrequency_growth
#check @lattice_lowFrequency_finite
#check @lattice_weighted_lowFrequency_lt_top

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
