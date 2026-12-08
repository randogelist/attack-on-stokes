import MasterPackage.WeilContourClusterPacketV47_uncompiled
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilContourMeshV48

/-! UNCOMPILED. Finite, equally spaced samples on a parametrized contour
edge, including both endpoints. A conservative left-endpoint rule
gives a certified error L/J+eta for a unit-parameter complex integral.
All Lipschitz and sample-evaluation bounds are explicit inputs. -/

def unitNode (J j : ℕ) : ℝ := (j : ℝ)/(J : ℝ)

theorem unitNode_mem (J j : ℕ) (hJ : 0 < J) (hj : j ≤ J) :
    unitNode J j ∈ Set.Icc (0 : ℝ) 1 := by
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  unfold unitNode
  exact ⟨by positivity, (div_le_iff₀ hJr).mpr (by
    rw [one_mul]; exact_mod_cast hj)⟩

theorem unitNode_mono (J : ℕ) : Monotone (unitNode J) := by
  intro i j hij
  unfold unitNode
  exact div_le_div_of_nonneg_right (by exact_mod_cast hij) (by positivity)

theorem unitNode_zero (J : ℕ) : unitNode J 0 = 0 := by
  simp [unitNode]

theorem unitNode_end (J : ℕ) (hJ : 0 < J) : unitNode J J = 1 := by
  have h : (J : ℝ) ≠ 0 := by exact_mod_cast hJ.ne'
  exact div_self h

theorem unitNode_step (J j : ℕ) :
    unitNode J (j+1)-unitNode J j = 1/(J : ℝ) := by
  unfold unitNode
  push_cast
  ring

/-- The extra endpoint j=J is useful for certifying nonvanishing.
No coverage or mesh approximation is assumed in this lemma. -/
theorem UNIT_MESH_COVERS
    (J : ℕ) (hJ : 0 < J) (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    ∃ j : ℕ, j ≤ J ∧ |u-unitNode J j| ≤ 1/(J : ℝ) := by
  let j := Nat.floor ((J : ℝ)*u)
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hU : 0 ≤ (J : ℝ)*u := mul_nonneg hJr.le hu.1
  have hLo : (j : ℝ) ≤ (J : ℝ)*u := Nat.floor_le hU
  have hHi : (J : ℝ)*u < (j : ℝ)+1 := Nat.lt_floor_add_one _
  have hJR : (J : ℝ)*u ≤ (J : ℝ) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hu.2 hJr.le
  have hj : j ≤ J := by exact_mod_cast (hLo.trans hJR)
  refine ⟨j,hj,?_⟩
  have hl : unitNode J j ≤ u := by
    unfold unitNode
    exact (div_le_iff₀ hJr).mpr (by simpa only [mul_comm] using hLo)
  have hh : u-unitNode J j ≤ 1/(J : ℝ) := by
    unfold unitNode
    apply (le_div_iff₀ hJr).mpr
    have he : ((j : ℝ)/(J : ℝ))*(J : ℝ) = (j : ℝ) := by
      field_simp [hJr.ne']
    rw [sub_mul,he]
    linarith only [hHi]
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact hh

theorem lipschitz_on_unit_continuous
    (f : ℝ → ℂ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1,
      ‖f u-f v‖ ≤ L*|u-v|) :
    ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro b hb e he
  have hden : 0 < L+1 := by linarith
  refine ⟨e/(L+1),div_pos he hden,?_⟩
  intro a ha hab
  rw [Real.dist_eq] at hab
  rw [dist_eq_norm]
  have h := (lt_div_iff₀ hden).mp hab
  exact (hLip a ha b hb).trans_lt
    ((mul_le_mul_of_nonneg_right (show L ≤ L+1 by linarith)
      (abs_nonneg _)).trans_lt (by simpa only [mul_comm] using h))

def unitQuadrature (J : ℕ) (v : ℕ → ℂ) : ℂ :=
  ∑ j ∈ Finset.range J, (1/(J : ℝ)) • v j

/-- Complex quadrature error from a pointwise Lipschitz bound and
independently certified complex node errors. The integrability of
the actual function is derived from the Lipschitz input. -/
theorem COMPLEX_UNIT_QUADRATURE_ERROR
    (f : ℝ → ℂ) (J : ℕ) (hJ : 0 < J) (L η : ℝ)
    (hL : 0 ≤ L) (v : ℕ → ℂ)
    (hLip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ w ∈ Set.Icc (0 : ℝ) 1,
      ‖f u-f w‖ ≤ L*|u-w|)
    (hEval : ∀ j : ℕ, j < J → ‖v j-f (unitNode J j)‖ ≤ η) :
    ‖(∫ u in (0 : ℝ)..1, f u)-unitQuadrature J v‖ ≤ L/(J : ℝ)+η := by
  have hJr : 0 < (J : ℝ) := by exact_mod_cast hJ
  let d : ℝ := 1/(J : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hc := lipschitz_on_unit_continuous f L hL hLip
  have hi (j : ℕ) (hj : j < J) :
      IntervalIntegrable f volume (unitNode J j) (unitNode J (j+1)) := by
    have hmono := unitNode_mono J (show j≤j+1 by omega)
    apply ContinuousOn.intervalIntegrable_of_Icc hmono
    apply hc.mono
    intro t ht
    exact ⟨(unitNode_mem J j hJ hj.le).1.trans ht.1,
      ht.2.trans (unitNode_mem J (j+1) hJ (by omega)).2⟩
  have hcell (j : ℕ) (hj : j < J) :
      ‖(∫ u in unitNode J j..unitNode J (j+1), f u)-d • v j‖ ≤
        (L*d+η)*d := by
    have hmono := unitNode_mono J (show j≤j+1 by omega)
    have hstep : unitNode J (j+1)-unitNode J j = d := unitNode_step J j
    have hn := unitNode_mem J j hJ hj.le
    have hb := unitNode_mem J (j+1) hJ (by omega)
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := unitNode J j) (b := unitNode J (j+1))
      (C := L*d+η) (f := fun u => f u-v j) (by
        intro u hu
        have hu' : u ∈ Set.Ioc (unitNode J j) (unitNode J (j+1)) := by
          simpa only [Set.uIoc_of_le hmono] using hu
        have hu1 : u ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨hn.1.trans hu'.1.le,hu'.2.trans hb.2⟩
        have hdist : |u-unitNode J j| ≤ d := by
          rw [abs_of_nonneg (sub_nonneg.mpr hu'.1.le)]
          linarith only [hu'.2,hstep]
        have hl := (hLip u hu1 (unitNode J j) hn).trans
          (mul_le_mul_of_nonneg_left hdist hL)
        have hv : ‖f (unitNode J j)-v j‖ ≤ η := by
          rw [norm_sub_rev]
          exact hEval j hj
        rw [show f u-v j = (f u-f (unitNode J j))+
          (f (unitNode J j)-v j) by ring]
        exact (norm_add_le _ _).trans (add_le_add hl hv))
    rw [intervalIntegral.integral_sub (hi j hj) intervalIntegrable_const,
      intervalIntegral.integral_const,hstep,abs_of_nonneg hd] at he
    exact he
  have hsum := intervalIntegral.sum_integral_adjacent_intervals
    (a := unitNode J) (n := J) (f := f) (μ := volume) hi
  rw [unitNode_zero J,unitNode_end J hJ] at hsum
  rw [← hsum,unitQuadrature,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range J,
        ‖(∫ u in unitNode J j..unitNode J (j+1), f u)-d • v j‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range J, (L*d+η)*d :=
      Finset.sum_le_sum (fun j hj => hcell j (Finset.mem_range.mp hj))
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      dsimp [d]
      field_simp [hJr.ne'] <;> ring

/-- A quotient enclosure using positive lower bounds on BOTH
denominators. The second numerator is the reference value. -/
theorem COMPLEX_QUOTIENT_DIFFERENCE
    (p q r s : ℂ) (μ A B D : ℝ) (hμ : 0 < μ)
    (hq : μ ≤ ‖q‖) (hs : μ ≤ ‖s‖)
    (hA : ‖p-r‖ ≤ A) (hB : ‖r‖ ≤ B) (hD : ‖q-s‖ ≤ D) :
    ‖p/q-r/s‖ ≤ A/μ+B*D/μ^2 := by
  have hq0 : q ≠ 0 := norm_pos_iff.mp (hμ.trans_le hq)
  have hs0 : s ≠ 0 := norm_pos_iff.mp (hμ.trans_le hs)
  have hqpos := hμ.trans_le hq
  have hspos := hμ.trans_le hs
  have hA0 := (norm_nonneg _).trans hA
  have hB0 := (norm_nonneg _).trans hB
  have hD0 := (norm_nonneg _).trans hD
  have hden : μ^2 ≤ ‖q‖*‖s‖ := by
    rw [pow_two]
    exact mul_le_mul hq hs hμ.le hqpos.le
  have hfirst : ‖(p-r)/q‖ ≤ A/μ := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_right hA hqpos.le).trans
      (div_le_div_of_nonneg_left hA0 hμ hq)
  have hsecond : ‖r*(s-q)/(q*s)‖ ≤ B*D/μ^2 := by
    rw [norm_div,norm_mul,norm_mul,norm_sub_rev s q]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul hB hD (norm_nonneg _) hB0)
      (mul_nonneg hqpos.le hspos.le)).trans
        (div_le_div_of_nonneg_left (mul_nonneg hB0 hD0) (pow_pos hμ _) hden)
  rw [show p/q-r/s = (p-r)/q+r*(s-q)/(q*s) by
    field_simp [hq0,hs0] <;> ring]
  exact (norm_add_le _ _).trans (add_le_add hfirst hsecond)

end MasterPackage.WeilContourMeshV48
