import LanglandsAssembly.AHVRPNTFixedTailBoundaryTailRate
import LanglandsAssembly.AHVRPNTFixedTailPrincipalCellLocalL1
import Mathlib.MeasureTheory.Function.LpSpace.Basic

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace LanglandsAssembly
namespace AHVRPNTFixedTailMainRange

open AHVRPNTSharpCutoff
open AHVRPNTFixedTailBanachAbel
open AHVRPNTFixedTailBoundaryL1
open AHVRPNTFixedTailBoundaryAbelIdentity
open AHVRPNTFixedTailBoundaryTailRate
open AHVRPNTFixedTailPrincipalCellLocalL1
open AHVRPNTFixedTailPrincipalCellTail

open Finset

/-!
# Fixed-response tail for the main range X >= 2

The critical-boundary Abel block and the principal-cell correction have already
been bounded separately at the exact frozen tailRate. This module identifies
the pointwise boundary tail with the actual boundary L1 Abel block, telescopes
the finite fixed-response increments, and adds the two estimates.

The result closes the full FixedAbscissaTailControl estimate for all starting
cutoffs X >= 2. Only the two finite initial cutoffs X=0,1 remain to be absorbed
into the final constant.
-/

/-- Pointwise critical-boundary contribution, indexed exactly as the fixed
response increments from X to Y. -/
def boundaryRealTail
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b : ℝ) (X Y : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (Y - X),
    powerWeight b (X + i) *
      (boundarySum χ (X + i + 1) t -
        boundarySum χ (X + i) t)

theorem boundaryRealTail_continuous
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b : ℝ) (X Y : ℕ) (hX : 1 ≤ X) :
    Continuous (boundaryRealTail χ b X Y) := by
  unfold boundaryRealTail
  apply continuous_finsetSum
  intro i hi
  exact continuous_const.mul
    ((BOUNDARY_SUM_CONTINUOUS χ (X + i + 1) (by omega)).sub
      (BOUNDARY_SUM_CONTINUOUS χ (X + i) (by omega)))

def boundaryRealTailIntegrable
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (X Y : ℕ) (hX : 1 ≤ X) :
    Integrable (boundaryRealTail χ b X Y)
      (volume.restrict (Icc (-T) T)) :=
  (boundaryRealTail_continuous χ b X Y hX).integrableOn_Icc

def boundaryRealTailL1
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (X Y : ℕ) (hX : 1 ≤ X) :
    ℝ →₁[volume.restrict (Icc (-T) T)] ℝ :=
  (boundaryRealTailIntegrable χ T b X Y hX).toL1
    (boundaryRealTail χ b X Y)

theorem norm_boundaryRealTailL1
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (X Y : ℕ) (hX : 1 ≤ X) :
    ‖boundaryRealTailL1 χ T b X Y hX‖ =
      localL1 (boundaryRealTail χ b X Y) T := by
  unfold boundaryRealTailL1 localL1
  rw [L1.norm_eq_integral_norm]
  calc
    (∫ t,
        ‖(boundaryRealTailIntegrable χ T b X Y hX).toL1
            (boundaryRealTail χ b X Y) t‖
        ∂volume.restrict (Icc (-T) T))
        =
      ∫ t, ‖boundaryRealTail χ b X Y t‖
        ∂volume.restrict (Icc (-T) T) := by
          apply integral_congr_ae
          exact
            ((boundaryRealTailIntegrable χ T b X Y hX).coeFn_toL1).fun_comp norm
    _ = ∫ t in Icc (-T) T,
        |boundaryRealTail χ b X Y t| := by
          simp only [Real.norm_eq_abs]

/-- The pointwise boundary tail represents exactly the already bounded Banach
Abel block. -/
theorem boundaryRealTailL1_eq_boundaryAbelBlock
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b : ℝ) (X Y : ℕ)
    (hX : 1 ≤ X) (hXY : X ≤ Y) :
    boundaryRealTailL1 χ T b X Y hX =
      boundaryAbelBlock χ T b (X - 1) (Y - X) := by
  unfold boundaryAbelBlock weightedIncrementBlock
  ext1
  let μ : Measure ℝ := volume.restrict (Icc (-T) T)
  have hleft :
      ∀ᵐ t ∂μ,
        boundaryRealTailL1 χ T b X Y hX t =
          boundaryRealTail χ b X Y t := by
    simpa [boundaryRealTailL1, μ] using
      (boundaryRealTailIntegrable χ T b X Y hX).coeFn_toL1
  have hsum :
      ∀ᵐ t ∂μ,
        (∑ i ∈ range (Y - X),
          boundaryWeight b (X - 1 + i) •
            (boundaryL1 χ T (X - 1 + i + 1) -
              boundaryL1 χ T (X - 1 + i))) t =
        ∑ i ∈ range (Y - X),
          (boundaryWeight b (X - 1 + i) •
            (boundaryL1 χ T (X - 1 + i + 1) -
              boundaryL1 χ T (X - 1 + i))) t := by
    simpa [μ] using
      Lp.coeFn_finsetSum
        (range (Y - X))
        (fun i =>
          boundaryWeight b (X - 1 + i) •
            (boundaryL1 χ T (X - 1 + i + 1) -
              boundaryL1 χ T (X - 1 + i)))
  have hterms :
      ∀ᵐ t ∂μ, ∀ i ∈ range (Y - X),
        (boundaryWeight b (X - 1 + i) •
          (boundaryL1 χ T (X - 1 + i + 1) -
            boundaryL1 χ T (X - 1 + i))) t =
        powerWeight b (X + i) *
          (boundarySum χ (X + i + 1) t -
            boundarySum χ (X + i) t) := by
    rw [Filter.eventually_all_finset]
    intro i hi
    have hsub :=
      Lp.coeFn_sub
        (boundaryL1 χ T (X - 1 + i + 1))
        (boundaryL1 χ T (X - 1 + i))
    have hsmul :=
      Lp.coeFn_smul
        (boundaryWeight b (X - 1 + i))
        (boundaryL1 χ T (X - 1 + i + 1) -
          boundaryL1 χ T (X - 1 + i))
    have hA :
        ∀ᵐ t ∂μ,
          boundaryL1 χ T (X - 1 + i + 1) t =
            boundarySum χ (X - 1 + i + 2) t := by
      simpa [boundaryL1, μ] using
        (boundaryIntegrable χ T (X - 1 + i + 1)).coeFn_toL1
    have hB :
        ∀ᵐ t ∂μ,
          boundaryL1 χ T (X - 1 + i) t =
            boundarySum χ (X - 1 + i + 1) t := by
      simpa [boundaryL1, μ] using
        (boundaryIntegrable χ T (X - 1 + i)).coeFn_toL1
    filter_upwards [hsub, hsmul, hA, hB] with t hs hm ha hb'
    rw [hm, hs, ha, hb']
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    unfold boundaryWeight
    convert rfl using 1 <;> omega
  filter_upwards [hleft, hsum, hterms] with t hl hs ht
  rw [hl, hs]
  unfold boundaryRealTail
  apply sum_congr rfl
  intro i hi
  exact ht i hi

theorem LOCAL_L1_BOUNDARY_REAL_TAIL_LE_TAIL_RATE
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b0 b1 C : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1) (hC : 0 ≤ C)
    (hscaled :
      ∀ X : ℕ, scaledBoundaryNorm χ T (b0 / 2) X ≤ C)
    (X Y : ℕ) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (b : ℝ) (hbL : b0 ≤ b) (hbR : b ≤ b1) :
    localL1 (boundaryRealTail χ b X Y) T ≤
      C * uniformBoundaryAbelCoefficient b0 b1 *
        tailRate b0 X := by
  rw [← norm_boundaryRealTailL1 χ T b X Y hX,
    boundaryRealTailL1_eq_boundaryAbelBlock χ T b X Y hX hXY]
  exact BOUNDARY_ABEL_BLOCK_NORM_LE_TAIL_RATE
    χ T b0 b1 C hb0 hb01 hC hscaled X Y hX hXY b hbL hbR

theorem principalCellRealTail_eq_range
    (b : ℝ) (X Y : ℕ) (t : ℝ) :
    principalCellRealTail b X Y t =
      ∑ i ∈ range (Y - X),
        (principalCellError b t (X + i)).re := by
  unfold principalCellRealTail
  rw [sum_Ico_eq_sum_range]

/-- The principal correction selected by the conductor-one branch. -/
def selectedPrincipalTail
    (q : ℕ) (b : ℝ) (X Y : ℕ) (t : ℝ) : ℝ :=
  if q = 1 then principalCellRealTail b X Y t else 0

theorem selectedPrincipalTail_continuous
    (q : ℕ) (b : ℝ) (hb : 0 ≤ b)
    (X Y : ℕ) (hX : 1 ≤ X) :
    Continuous (selectedPrincipalTail q b X Y) := by
  by_cases hq : q = 1
  · simp only [selectedPrincipalTail, if_pos hq]
    exact principalCellRealTail_continuous b hb X Y hX
  · simp only [selectedPrincipalTail, if_neg hq]
    exact continuous_const

theorem LOCAL_L1_SELECTED_PRINCIPAL_TAIL_LE_TAIL_RATE
    (q : ℕ)
    (b0 b1 b T : ℝ)
    (hb0 : 0 < b0) (hb01 : b0 ≤ b1)
    (hbL : b0 ≤ b) (hbR : b ≤ b1)
    (hT : 0 < T)
    (X Y : ℕ) (hX : 2 ≤ X) (hXY : X ≤ Y) :
    localL1 (selectedPrincipalTail q b X Y) T ≤
      (2 * T * principalCellTailCoefficient b0 b1) *
        tailRate b0 X := by
  by_cases hq : q = 1
  · simp only [selectedPrincipalTail, if_pos hq]
    exact PRINCIPAL_CELL_LOCAL_L1_TAIL_LE_TAIL_RATE
      b0 b1 b T hb0 hb01 hbL hbR hT X Y hX hXY
  · simp only [selectedPrincipalTail, if_neg hq]
    unfold localL1
    simp
    exact mul_nonneg
      (mul_nonneg
        (by positivity)
        (principalCellTailCoefficient_nonneg b0 b1 hb0 hb01))
      (Real.rpow_nonneg (by positivity) _)

/-- Finite telescoping identity for the actual fixed response. -/
theorem FIXED_RESPONSE_SUB_EQ_BOUNDARY_PLUS_PRINCIPAL
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (b t : ℝ)
    (X Y : ℕ) (hX : 1 ≤ X) (hXY : X ≤ Y) :
    fixedResponse χ Y b t - fixedResponse χ X b t =
      -boundaryRealTail χ b X Y t +
        selectedPrincipalTail q b X Y t := by
  have htel :
      (∑ i ∈ range (Y - X),
        (fixedResponse χ (X + i + 1) b t -
          fixedResponse χ (X + i) b t)) =
        fixedResponse χ Y b t - fixedResponse χ X b t := by
    have h :=
      sum_range_sub
        (fun i => fixedResponse χ (X + i) b t)
        (Y - X)
    simpa [Nat.add_assoc, Nat.add_sub_of_le hXY] using h
  rw [← htel]
  by_cases hq : q = 1
  · simp only [selectedPrincipalTail, if_pos hq,
      principalCellRealTail_eq_range]
    calc
      (∑ i ∈ range (Y - X),
        (fixedResponse χ (X + i + 1) b t -
          fixedResponse χ (X + i) b t))
          =
        ∑ i ∈ range (Y - X),
          (-powerWeight b (X + i) *
              (boundarySum χ (X + i + 1) t -
                boundarySum χ (X + i) t) +
            (principalCellError b t (X + i)).re) := by
              apply sum_congr rfl
              intro i hi
              simpa [hq] using
                FIXED_RESPONSE_INCREMENT_IDENTITY
                  χ b t (X + i) (by omega)
      _ =
        -(∑ i ∈ range (Y - X),
          powerWeight b (X + i) *
            (boundarySum χ (X + i + 1) t -
              boundarySum χ (X + i) t)) +
        ∑ i ∈ range (Y - X),
          (principalCellError b t (X + i)).re := by
            rw [sum_add_distrib, ← sum_neg_distrib]
            rfl
      _ = -boundaryRealTail χ b X Y t +
          ∑ i ∈ range (Y - X),
            (principalCellError b t (X + i)).re := by
            rfl
  · simp only [selectedPrincipalTail, if_neg hq]
    calc
      (∑ i ∈ range (Y - X),
        (fixedResponse χ (X + i + 1) b t -
          fixedResponse χ (X + i) b t))
          =
        ∑ i ∈ range (Y - X),
          (-powerWeight b (X + i) *
            (boundarySum χ (X + i + 1) t -
              boundarySum χ (X + i) t)) := by
              apply sum_congr rfl
              intro i hi
              simpa [hq] using
                FIXED_RESPONSE_INCREMENT_IDENTITY
                  χ b t (X + i) (by omega)
      _ =
        -(∑ i ∈ range (Y - X),
          powerWeight b (X + i) *
            (boundarySum χ (X + i + 1) t -
              boundarySum χ (X + i) t)) := by
            rw [sum_neg_distrib]
      _ = -boundaryRealTail χ b X Y t := by rfl

theorem localL1_neg_add_le
    (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (T : ℝ) :
    localL1 (fun t => -f t + g t) T ≤
      localL1 f T + localL1 g T := by
  unfold localL1
  have hfi :
      IntegrableOn (fun t : ℝ => |f t|) (Icc (-T) T) :=
    hf.abs.integrableOn_Icc
  have hgi :
      IntegrableOn (fun t : ℝ => |g t|) (Icc (-T) T) :=
    hg.abs.integrableOn_Icc
  have hsum := hfi.add hgi
  calc
    (∫ t in Icc (-T) T, |-f t + g t|)
        ≤ ∫ t in Icc (-T) T, (|f t| + |g t|) := by
          exact setIntegral_mono_on
            ((hf.neg.add hg).abs.integrableOn_Icc)
            hsum measurableSet_Icc
            (fun t ht => by
              simpa only [abs_neg] using abs_add (-f t) (g t))
    _ =
      (∫ t in Icc (-T) T, |f t|) +
        ∫ t in Icc (-T) T, |g t| := by
          exact integral_add hfi hgi

def mainRangeTailCoefficient
    (T b0 b1 C : ℝ) : ℝ :=
  C * uniformBoundaryAbelCoefficient b0 b1 +
    2 * T * principalCellTailCoefficient b0 b1

theorem mainRangeTailCoefficient_nonneg
    (T b0 b1 C : ℝ)
    (hT : 0 < T) (hb0 : 0 < b0)
    (hb01 : b0 ≤ b1) (hC : 0 ≤ C) :
    0 ≤ mainRangeTailCoefficient T b0 b1 C := by
  unfold mainRangeTailCoefficient
  exact add_nonneg
    (mul_nonneg hC
      (uniformBoundaryAbelCoefficient_nonneg b0 b1 hb0 hb01))
    (mul_nonneg
      (mul_nonneg (by linarith) (le_refl T))
      (principalCellTailCoefficient_nonneg b0 b1 hb0 hb01))

/-- Full fixed-response tail estimate for every start cutoff X >= 2. -/
theorem FIXED_RESPONSE_LOCAL_L1_TAIL_LE_TAIL_RATE_OF_TWO_LE
    {q : ℕ} (χ : DirichletCharacter ℂ q)
    (T b0 b1 C : ℝ)
    (hT : 0 < T) (hb0 : 0 < b0)
    (hb01 : b0 ≤ b1) (hC : 0 ≤ C)
    (hscaled :
      ∀ X : ℕ, scaledBoundaryNorm χ T (b0 / 2) X ≤ C)
    (X Y : ℕ) (hX : 2 ≤ X) (hXY : X ≤ Y)
    (b : ℝ) (hbL : b0 ≤ b) (hbR : b ≤ b1) :
    localL1
        (fun t => fixedResponse χ Y b t -
          fixedResponse χ X b t) T
      ≤ mainRangeTailCoefficient T b0 b1 C *
          tailRate b0 X := by
  have hfun :
      (fun t => fixedResponse χ Y b t -
        fixedResponse χ X b t) =
      fun t =>
        -boundaryRealTail χ b X Y t +
          selectedPrincipalTail q b X Y t := by
    funext t
    exact FIXED_RESPONSE_SUB_EQ_BOUNDARY_PLUS_PRINCIPAL
      χ b t X Y (by omega) hXY
  rw [hfun]
  have hb : 0 ≤ b := le_trans hb0.le hbL
  have htri :=
    localL1_neg_add_le
      (boundaryRealTail χ b X Y)
      (selectedPrincipalTail q b X Y)
      (boundaryRealTail_continuous χ b X Y (by omega))
      (selectedPrincipalTail_continuous q b hb X Y (by omega))
      T
  have hboundary :=
    LOCAL_L1_BOUNDARY_REAL_TAIL_LE_TAIL_RATE
      χ T b0 b1 C hb0 hb01 hC hscaled
      X Y (by omega) hXY b hbL hbR
  have hprincipal :=
    LOCAL_L1_SELECTED_PRINCIPAL_TAIL_LE_TAIL_RATE
      q b0 b1 b T hb0 hb01 hbL hbR hT
      X Y hX hXY
  calc
    localL1
        (fun t =>
          -boundaryRealTail χ b X Y t +
            selectedPrincipalTail q b X Y t) T
        ≤
      localL1 (boundaryRealTail χ b X Y) T +
        localL1 (selectedPrincipalTail q b X Y) T := htri
    _ ≤
      C * uniformBoundaryAbelCoefficient b0 b1 *
          tailRate b0 X +
        (2 * T * principalCellTailCoefficient b0 b1) *
          tailRate b0 X :=
      add_le_add hboundary hprincipal
    _ =
      mainRangeTailCoefficient T b0 b1 C *
        tailRate b0 X := by
      unfold mainRangeTailCoefficient
      ring

end AHVRPNTFixedTailMainRange
end LanglandsAssembly
