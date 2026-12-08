import MasterPackage.WeilArchimedeanTailV43_uncompiled

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped BigOperators Topology Interval

namespace MasterPackage.WeilArchimedeanQuadratureV43

open AttackOnTPC.FixedAnchor
open AttackOnTPC.WeilKernel
open WeilFiniteKernelStabilityV42
open WeilFiniteNumericalPacketV42
open WeilDigammaSeriesV43
open WeilArchimedeanTailV43

/-!
SOURCE ONLY — UNCOMPILED.
Construct the V42 archimedean integral error from three independently
controlled quantities: the rational digamma truncation, the compact
midpoint quadrature, and the exterior tail. No numerical evaluator is
claimed. The classical digamma partial fraction identity remains explicit.
-/

def archimedeanLipschitzBound (n : ℕ) (H : ℝ) : ℝ :=
  isolationRadius n/Real.pi *
    ((isolationRadius n+frequency n)*(12+Real.log (2+H))+33*H)

theorem archimedeanLipschitzBound_nonneg
    (n : ℕ) (hn : 2 ≤ n) (H : ℝ) (hH : 0 ≤ H) :
    0 ≤ archimedeanLipschitzBound n H := by
  have hd := radius_pos hn
  have hw := frequency_nonneg n
  have hlog : 0 ≤ Real.log (2+H) := Real.log_nonneg (by linarith)
  unfold archimedeanLipschitzBound
  positivity

theorem ARCH_INTEGRAND_COMPACT_LIPSCHITZ
    (hD : DigammaPartialFraction) (n : ℕ) (hn : 2 ≤ n)
    (H t u : ℝ) (ht : |t| ≤ H) (hu : |u| ≤ H) :
    |archimedeanIntegrand n t-archimedeanIntegrand n u| ≤
      archimedeanLipschitzBound n H*|t-u| := by
  have hH := (abs_nonneg t).trans ht
  have hd := radius_pos hn
  have hw := frequency_nonneg n
  have hD' : |realDigamma u| ≤ 12+Real.log (2+H) := by
    have hl := Real.log_le_log (show 0<2+|u| by positivity)
      (show 2+|u|≤2+H by linarith)
    linarith [REAL_DIGAMMA_LOG_ENVELOPE hD u]
  have hD'' : 0 ≤ 12+Real.log (2+H) := (abs_nonneg _).trans hD'
  change |realTest n t*realDigamma t-realTest n u*realDigamma u| ≤ _
  calc
    _ ≤ |realTest n t|*|realDigamma t-realDigamma u|+
      |realTest n t-realTest n u|*|realDigamma u| :=
        abs_product_difference_le _ _ _ _
    _ ≤ (isolationRadius n/Real.pi)*(33*H*|t-u|)+
      ((isolationRadius n/Real.pi)*(isolationRadius n+frequency n)*|t-u|)*
        (12+Real.log (2+H)) := by
      exact add_le_add
        (mul_le_mul (abs_realTest_le_amplitude n hn t)
          (REAL_DIGAMMA_COMPACT_LIPSCHITZ hD H t u ht hu)
          (abs_nonneg _) (by positivity))
        (mul_le_mul (REAL_TEST_ABS_DIFFERENCE_LE n hn t u) hD'
          (abs_nonneg _) (by positivity))
    _ = _ := by unfold archimedeanLipschitzBound; ring

/-- The area under the distance to the midpoint of a cell. -/
theorem midpoint_distance_integral (a b : ℝ) (hab : a ≤ b) :
    (∫ t in a..b, |t-(a+b)/2|)=(b-a)^2/4 := by
  let m := (a+b)/2
  have ham : a ≤ m := by dsimp [m]; linarith
  have hmb : m ≤ b := by dsimp [m]; linarith
  have hc : Continuous (fun t : ℝ => |t-m|) := by fun_prop
  change (∫ t in a..b, |t-m|)=_
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable a m) (hc.intervalIntegrable m b)]
  have hl : (∫ t in a..m, |t-m|)=(∫ t in a..m, m-t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc a m := by
      simpa only [Set.uIcc_of_le ham] using ht
    rw [abs_of_nonpos (sub_nonpos.mpr ht'.2)]
    ring
  have hr : (∫ t in m..b, |t-m|)=(∫ t in m..b, t-m) := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc m b := by
      simpa only [Set.uIcc_of_le hmb] using ht
    exact abs_of_nonneg (sub_nonneg.mpr ht'.1)
  rw [hl,hr,intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id.intervalIntegrable a m),
    intervalIntegral.integral_sub (continuous_id.intervalIntegrable m b)
      intervalIntegrable_const]
  simp only [integral_id,intervalIntegral.integral_const,smul_eq_mul]
  dsimp [m]
  ring

/-- Exact one-cell midpoint error using the integrated Lipschitz distance. -/
theorem midpoint_cell_error (f : ℝ → ℝ) (hf : Continuous f)
    (a b L : ℝ) (hab : a ≤ b)
    (hLip : ∀ t ∈ Set.Icc a b, |f t-f ((a+b)/2)| ≤ L*|t-(a+b)/2|) :
    |(∫ t in a..b, f t)-(b-a)*f ((a+b)/2)| ≤ L*(b-a)^2/4 := by
  let m := (a+b)/2
  have hc : Continuous (fun t : ℝ => L*|t-m|) := by fun_prop
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (μ := volume) (f := fun t => f t-f m) (g := fun t => L*|t-m|) hab
    (Eventually.of_forall (fun t (ht : t ∈ Set.Ioc a b) => by
      rw [Real.norm_eq_abs]
      exact hLip t (Set.Ioc_subset_Icc_self ht)))
    (hc.intervalIntegrable a b)
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable a b)
      intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,
    intervalIntegral.integral_const_mul,midpoint_distance_integral a b hab] at h
  simpa only [Real.norm_eq_abs,mul_div_assoc] using h

def gridWidth (H : ℝ) (J : ℕ) : ℝ := 2*H/(J : ℝ)
def gridPoint (H : ℝ) (J j : ℕ) : ℝ := -H+gridWidth H J*(j : ℝ)
def gridMidpoint (H : ℝ) (J j : ℕ) : ℝ :=
  (gridPoint H J j+gridPoint H J (j+1))/2

theorem gridPoint_step (H : ℝ) (J j : ℕ) :
    gridPoint H J (j+1)-gridPoint H J j=gridWidth H J := by
  unfold gridPoint
  push_cast
  ring

theorem gridPoint_zero (H : ℝ) (J : ℕ) : gridPoint H J 0 = -H := by
  simp [gridPoint]

theorem gridPoint_end (H : ℝ) (J : ℕ) (hJ : 0 < J) :
    gridPoint H J J=H := by
  have hj : (J : ℝ)≠0 := by exact_mod_cast hJ.ne'
  unfold gridPoint gridWidth
  field_simp [hj] <;> ring

theorem gridPoint_mono (H : ℝ) (hH : 0 ≤ H) (J : ℕ) :
    Monotone (gridPoint H J) := by
  intro i j hij
  unfold gridPoint
  have h : (i : ℝ)≤j := by exact_mod_cast hij
  have hw : 0 ≤ gridWidth H J := by unfold gridWidth; positivity
  linarith [mul_le_mul_of_nonneg_left h hw]

theorem grid_integral_sum (f : ℝ → ℝ) (hf : Continuous f)
    (H : ℝ) (J K : ℕ) :
    (∑ j ∈ Finset.range K, ∫ t in gridPoint H J j..gridPoint H J (j+1), f t)=
      ∫ t in gridPoint H J 0..gridPoint H J K, f t := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ,ih]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

def midpointSum (H : ℝ) (J : ℕ) (v : ℕ → ℝ) : ℝ :=
  gridWidth H J*∑ j ∈ Finset.range J, v j

/-- Composite midpoint error with additional uniform node evaluation error. -/
theorem COMPOSITE_MIDPOINT_ERROR
    (f : ℝ → ℝ) (hf : Continuous f) (H L η : ℝ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (J : ℕ) (hJ : 0 < J)
    (v : ℕ → ℝ)
    (hLip : ∀ t ∈ Set.Icc (-H) H, ∀ u ∈ Set.Icc (-H) H,
      |f t-f u| ≤ L*|t-u|)
    (hEval : ∀ j ∈ Finset.range J, |v j-f (gridMidpoint H J j)| ≤ η) :
    |(∫ t in -H..H, f t)-midpointSum H J v| ≤
      L*H^2/(J : ℝ)+2*H*η := by
  have hj : (J : ℝ)≠0 := by exact_mod_cast hJ.ne'
  have hw : 0 ≤ gridWidth H J := by unfold gridWidth; positivity
  have hmono := gridPoint_mono H hH J
  have hcell (j : ℕ) (hj' : j ∈ Finset.range J) :
      |(∫ t in gridPoint H J j..gridPoint H J (j+1), f t)-
        gridWidth H J*v j| ≤ L*(gridWidth H J)^2/4+gridWidth H J*η := by
    have hjlt := Finset.mem_range.mp hj'
    have hstep := hmono (show j≤j+1 by omega)
    have hleft : -H≤gridPoint H J j := by
      rw [← gridPoint_zero H J]
      exact hmono (Nat.zero_le _)
    have hright : gridPoint H J (j+1)≤H := by
      rw [← gridPoint_end H J hJ]
      exact hmono (by omega)
    have hmid : gridMidpoint H J j ∈ Set.Icc (-H) H := by
      unfold gridMidpoint
      exact ⟨by linarith,by linarith⟩
    have h := midpoint_cell_error f hf _ _ L hstep
      (fun t ht => hLip t ⟨hleft.trans ht.1,ht.2.trans hright⟩
        (gridMidpoint H J j) hmid)
    rw [gridPoint_step H J j] at h
    change |(∫ t in gridPoint H J j..gridPoint H J (j+1), f t)-
      gridWidth H J*f (gridMidpoint H J j)| ≤ L*(gridWidth H J)^2/4 at h
    have h' := mul_le_mul_of_nonneg_left (hEval j hj') hw
    calc
      _ = |((∫ t in gridPoint H J j..gridPoint H J (j+1), f t)-
        gridWidth H J*f (gridMidpoint H J j))+
        gridWidth H J*(f (gridMidpoint H J j)-v j)| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by
        rw [abs_mul,abs_of_nonneg hw,abs_sub_comm
          (f (gridMidpoint H J j)) (v j)]
        exact add_le_add h h')
  have hsum := grid_integral_sum f hf H J J
  rw [gridPoint_zero,gridPoint_end H J hJ] at hsum
  rw [← hsum,midpointSum,Finset.mul_sum,← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range J,
        |(∫ t in gridPoint H J j..gridPoint H J (j+1), f t)-
          gridWidth H J*v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range J,
        (L*(gridWidth H J)^2/4+gridWidth H J*η) :=
      Finset.sum_le_sum hcell
    _ = _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      unfold gridWidth
      field_simp [hj] <;> ring

/-- Finite series with an approximated Euler constant. -/
def digammaFiniteValue (K : ℕ) (g t : ℝ) : ℝ :=
  -g+∑ k ∈ Finset.range K, digammaTerm t k

theorem DIGAMMA_FINITE_VALUE_ERROR
    (hD : DigammaPartialFraction) (K : ℕ) (hK : 2 ≤ K)
    (g δ H t : ℝ) (hg : |g-Real.eulerMascheroniConstant|≤δ)
    (ht : |t|≤H) :
    |digammaFiniteValue K g t-realDigamma t|≤δ+digammaTailBound K H := by
  have hH := (abs_nonneg t).trans ht
  have hs : t^2≤H^2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have htail : digammaTailBound K t≤digammaTailBound K H := by
    unfold digammaTailBound
    exact add_le_add_left (div_le_div_of_nonneg_right hs (by positivity)) _
  have h := DIGAMMA_TRUNCATION_ERROR hD K hK t
  rw [show digammaFiniteValue K g t-realDigamma t =
      (Real.eulerMascheroniConstant-g)+(digammaApprox K t-realDigamma t) by
        unfold digammaFiniteValue digammaApprox; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm Real.eulerMascheroniConstant g,
    abs_sub_comm (digammaApprox K t) (realDigamma t)]
  exact add_le_add hg (h.trans htail)

/-- Actual finite-series integrand evaluation at a quadrature node,
    with independent certified error in the numerical evaluation. -/
theorem FINITE_NODE_ERROR
    (hD : DigammaPartialFraction) (n K : ℕ) (hn : 2 ≤ n) (hK : 2 ≤ K)
    (g δ H t v η : ℝ) (hg : |g-Real.eulerMascheroniConstant|≤δ)
    (ht : |t|≤H)
    (hv : |v-realTest n t*digammaFiniteValue K g t|≤η) :
    |v-archimedeanIntegrand n t| ≤
      η+(isolationRadius n/Real.pi)*(δ+digammaTailBound K H) := by
  have he := DIGAMMA_FINITE_VALUE_ERROR hD K hK g δ H t hg ht
  have hnon := (abs_nonneg _).trans he
  change |v-realTest n t*realDigamma t| ≤ _
  rw [show v-realTest n t*realDigamma t =
    (v-realTest n t*digammaFiniteValue K g t)+
      realTest n t*(digammaFiniteValue K g t-realDigamma t) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  exact add_le_add hv
    (mul_le_mul (abs_realTest_le_amplitude n hn t) he
      (abs_nonneg _) (div_nonneg (radius_pos hn).le Real.pi_pos.le))

/-- Complete explicit integral radius: exterior, midpoint discretization,
    finite digamma series, Euler constant, and local node evaluation. -/
def fullArchimedeanRadius (n K J : ℕ) (H δ η : ℝ) : ℝ :=
  2*envelope n*(13+Real.log (3*H))/H+
  archimedeanLipschitzBound n H*H^2/(J : ℝ)+
  2*H*(η+(isolationRadius n/Real.pi)*(δ+digammaTailBound K H))

theorem ARCHIMEDEAN_QUADRATURE_SUPPLIES_INTEGRAL_ERROR
    (hD : DigammaPartialFraction)
    (n K J : ℕ) (hn : 2 ≤ n) (hK : 2 ≤ K) (hJ : 0 < J)
    (H g δ η : ℝ) (hH : 1 ≤ H)
    (hg : |g-Real.eulerMascheroniConstant|≤δ)
    (v : ℕ → ℝ)
    (hv : ∀ j ∈ Finset.range J,
      |v j-realTest n (gridMidpoint H J j)*
        digammaFiniteValue K g (gridMidpoint H J j)|≤η) :
    |midpointSum H J v-(∫ t : ℝ, archimedeanIntegrand n t)|≤
      fullArchimedeanRadius n K J H δ η := by
  have hmono := gridPoint_mono H (by linarith) J
  have hquad := COMPOSITE_MIDPOINT_ERROR (archimedeanIntegrand n)
    (archimedeanIntegrand_continuous hD n) H
    (archimedeanLipschitzBound n H)
    (η+(isolationRadius n/Real.pi)*(δ+digammaTailBound K H))
    (by linarith) (archimedeanLipschitzBound_nonneg n hn H (by linarith))
    J hJ v
    (fun t ht u hu => ARCH_INTEGRAND_COMPACT_LIPSCHITZ hD n hn H t u
      (abs_le.mpr ht) (abs_le.mpr hu))
    (fun j hj => by
      have hleft : -H≤gridPoint H J j := by
        rw [← gridPoint_zero H J]
        exact hmono (Nat.zero_le _)
      have hright : gridPoint H J (j+1)≤H := by
        rw [← gridPoint_end H J hJ]
        exact hmono (by have := Finset.mem_range.mp hj; omega)
      have hstep := hmono (show j≤j+1 by omega)
      have ht : |gridMidpoint H J j|≤H := by
        unfold gridMidpoint
        exact abs_le.2 ⟨by linarith,by linarith⟩
      exact FINITE_NODE_ERROR hD n K hn hK g δ H _ _ η hg ht (hv j hj))
  have htail := ARCHIMEDEAN_INTEGRAL_TRUNCATION_ERROR hD n hn H hH
  rw [show midpointSum H J v-(∫ t : ℝ, archimedeanIntegrand n t) =
      (midpointSum H J v-(∫ t in -H..H, archimedeanIntegrand n t))+
      ((∫ t in -H..H, archimedeanIntegrand n t)-
        (∫ t : ℝ, archimedeanIntegrand n t)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_sub_comm (midpointSum H J v),abs_sub_comm
    (∫ t in -H..H, archimedeanIntegrand n t)]
  unfold fullArchimedeanRadius
  linarith only [hquad,htail]

end MasterPackage.WeilArchimedeanQuadratureV43

#print axioms MasterPackage.WeilArchimedeanQuadratureV43.ARCH_INTEGRAND_COMPACT_LIPSCHITZ
#print axioms MasterPackage.WeilArchimedeanQuadratureV43.COMPOSITE_MIDPOINT_ERROR
#print axioms MasterPackage.WeilArchimedeanQuadratureV43.DIGAMMA_FINITE_VALUE_ERROR
#print axioms MasterPackage.WeilArchimedeanQuadratureV43.ARCHIMEDEAN_QUADRATURE_SUPPLIES_INTEGRAL_ERROR
