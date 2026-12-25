import BUGEAUD_DURAND.UpperShellPrelean
import BUGEAUD_DURAND.LowerMergePrelean

/-! Exact finite arithmetic upper-count hypothesis, conversion to
geometric Hausdorff shell cost, and assembly into the remote endpoint.
Source-only PreLean; the two arithmetic estimates remain open. -/
namespace BugeaudDurand.UpperCost

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.Boundary
open BugeaudDurand.UpperShell BugeaudDurand.IntrinsicMeasure BugeaudDurand.LowerMerge

noncomputable section

def countExponent (t : ℝ) : ℝ := max δ (2-(1-δ)*t)

/-- WX-A2 in sufficient finite hit-count form. Only the integer counts
totalHits are unknown; the right hand side is an explicit real power.
No analytic dimension or cover estimate is postulated.
An eventual bound gives this formulation by enlarging the constant. -/
def UpperCountArithmetic : Prop :=
  ∀ t ε : ℝ, 2 < t → 0 < ε →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ,
      (totalHits t j:ℝ) ≤ C*((2:ℝ)^(countExponent t + ε))^j

theorem BD_countExponent_exact (t : ℝ) (ht : 0 < t) :
    countExponent t = t*max (δ/t) (δ+2/t-1) := by
  have h1 : t*(δ/t) = δ := by field_simp
  have h2 : t*(δ+2/t-1) = 2-(1-δ)*t := by field_simp <;> ring
  unfold countExponent
  rw [mul_max_of_nonneg _ _ ht.le,h1,h2]

theorem BD_shell_cost_real (t d : ℝ) (hd : 0 ≤ d) (j : ℕ) :
    (∑ w : ↥(hitWords t j), Metric.ediam (cylinderInterval w.val)^d) =
      ENNReal.ofReal ((hitWords t j).card *
        cylinderRadius (shellDepth t j)^d) := by
  classical
  have he (w : ↥(hitWords t j)) :
      Metric.ediam (cylinderInterval w.val)^d =
      ENNReal.ofReal (cylinderRadius (shellDepth t j)^d) := by
    rw [BD_cylinder_ediam,ENNReal.ofReal_rpow_of_nonneg
      (BD_cylinderRadius_pos _).le hd]
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem BD_shell_radius_power (t d : ℝ) (ht : 0 < t) (hd : 0 ≤ d) (j : ℕ) :
    cylinderRadius (shellDepth t j)^d ≤
      (3:ℝ)^d*((2:ℝ)^(-t*d))^j := by
  have h := Real.rpow_le_rpow (BD_cylinderRadius_pos _).le
    (BD_shell_radius t ht j).2 hd
  calc
    _ ≤ (3*((2:ℝ)^(-t))^j)^d := h
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤3) (by positivity)]
      congr 1
      calc
        (((2:ℝ)^(-t))^j)^d =
          (2:ℝ)^((-t)*(j:ℝ)*d) := by
            rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2),
              Real.rpow_mul (Real.rpow_nonneg (by norm_num) _),Real.rpow_natCast]
        _ = (2:ℝ)^((-t*d)*(j:ℝ)) := by congr 1; ring
        _ = _ := by rw [Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]

/-- Cost exponents add exactly: Q^(beta+epsilon) times Q^(-td).
A strict positive slack gives a geometric contraction in the shell index. -/
theorem BD_shell_cost_bound (t d ε C : ℝ) (ht : 0 < t) (hd : 0 ≤ d)
    (hC : 0 ≤ C)
    (hcount : ∀ j : ℕ,
      (totalHits t j:ℝ) ≤ C*((2:ℝ)^(countExponent t + ε))^j)
    (j : ℕ) :
    (∑ w : ↥(hitWords t j), Metric.ediam (cylinderInterval w.val)^d) ≤
      ENNReal.ofReal (C*(3:ℝ)^d)*
        ENNReal.ofReal ((2:ℝ)^(countExponent t + ε-t*d))^j := by
  rw [BD_shell_cost_real t d hd]
  have hc : ((hitWords t j).card:ℝ) ≤ (totalHits t j:ℝ) := by
    exact_mod_cast BD_hitWords_card_le t j
  have hr := BD_shell_radius_power t d ht hd j
  have hnon := Real.rpow_nonneg (BD_cylinderRadius_pos (shellDepth t j)).le d
  have hh : ((hitWords t j).card:ℝ)*cylinderRadius (shellDepth t j)^d ≤
      (C*(3:ℝ)^d)*((2:ℝ)^(countExponent t + ε-t*d))^j := by
    calc
      _ ≤ (C*((2:ℝ)^(countExponent t+ε))^j)*cylinderRadius (shellDepth t j)^d :=
        mul_le_mul_of_nonneg_right (hc.trans (hcount j)) hnon
      _ ≤ (C*((2:ℝ)^(countExponent t+ε))^j)*((3:ℝ)^d*((2:ℝ)^(-t*d))^j) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
      _ = (C*(3:ℝ)^d)*(((2:ℝ)^(countExponent t+ε))^j * ((2:ℝ)^(-t*d))^j) := by ring
      _ = _ := by
        rw [← mul_pow,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        simp only [sub_eq_add_neg,neg_mul]
  calc
    _ ≤ ENNReal.ofReal ((C*(3:ℝ)^d)*((2:ℝ)^(countExponent t+ε-t*d))^j) :=
      ENNReal.ofReal_le_ofReal hh
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*(3:ℝ)^d),
        ENNReal.ofReal_pow (by positivity : 0 ≤ (2:ℝ)^(countExponent t+ε-t*d))]

theorem BD_upper_hausdorff_zero (A : UpperCountArithmetic)
    (t d : ℝ) (ht : 2 < t) (hd : max (δ/t) (δ+2/t-1) < d) :
    Measure.hausdorffMeasure d (approximationSet t) = 0 := by
  have ht0 : 0 < t := by linarith
  have hb : 0 < max (δ/t) (δ+2/t-1) :=
    (div_pos BD_delta_pos_lt_one.1 ht0).trans_le (le_max_left _ _)
  have hd0 : 0 < d := hb.trans hd
  have hmul := mul_lt_mul_of_pos_left hd ht0
  rw [← BD_countExponent_exact t ht0] at hmul
  let ε := (t*d-countExponent t)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hslack : countExponent t+ε-t*d < 0 := by dsimp [ε]; linarith
  obtain ⟨C,hC,hcount⟩ := A t ε ht hε
  let r : ℕ → ENNReal := fun j => ENNReal.ofReal (3*((2:ℝ)^(-t))^j)
  have hbase0 : 0 ≤ (2:ℝ)^(-t) := Real.rpow_nonneg (by norm_num) _
  have hbase1 : (2:ℝ)^(-t) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos ht0)
  have hr : Tendsto r atTop (𝓝 0) := by
    have hh := (summable_geometric_of_lt_one hbase0 hbase1).tendsto_atTop_zero.const_mul (3:ℝ)
    simpa [r] using ENNReal.tendsto_ofReal hh
  have hra : Antitone r := by
    apply antitone_nat_of_succ_le
    intro n
    apply ENNReal.ofReal_le_ofReal
    change 3*((2:ℝ)^(-t))^(n+1) ≤ 3*((2:ℝ)^(-t))^n
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hbase1.le (pow_nonneg hbase0 n))
      (by norm_num)
  let ρ := ENNReal.ofReal ((2:ℝ)^(countExponent t+ε-t*d))
  have hρ : ρ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hslack)
  refine BD_geometric_tail_hausdorff_zero d (approximationSet t)
    (fun j (w : ↥(hitWords t j)) => cylinderInterval w.val)
    r hr hra ?_ ?_ (ENNReal.ofReal (C*(3:ℝ)^d)) ρ ENNReal.ofReal_ne_top hρ ?_
  · intro j w
    rw [BD_cylinder_ediam]
    exact ENNReal.ofReal_le_ofReal (BD_shell_radius t ht0 j).2
  · intro N
    exact BD_upper_tail_cover t (by linarith) N
  · intro j
    exact BD_shell_cost_bound t d ε C ht0 hd0.le hC hcount j

theorem BD_predicted_upper_from_counts (A : UpperCountArithmetic) (t : ℝ) (ht : 2 < t) :
    dimH (approximationSet t) ≤ predictedDim t := by
  unfold predictedDim
  apply BD_le_ofReal_of_intermediate
  intro d hd
  have ht0 : 0 < t := by linarith
  have hb : 0 < max (δ/t) (δ+2/t-1) :=
    (div_pos BD_delta_pos_lt_one.1 ht0).trans_le (le_max_left _ _)
  have hd0 : 0 ≤ d := (hb.trans hd).le
  let e : ℝ≥0 := ⟨d,hd0⟩
  have h := BD_dimH_le_from_null (approximationSet t) e (BD_upper_hausdorff_zero A t d ht hd)
  rw [← ENNReal.ofReal_coe_nnreal] at h
  exact h

/-- Exact conditional capstone: the only two research inputs are
the literal finite arithmetic upper counts and local quadratic
occupancy. No assumed Hausdorff dimension, measure, convergence,
transcendence, or boundary result appears in its statement. -/
theorem BD_REMOTE_CONDITIONAL (A : UpperCountArithmetic)
    (B : ExternalOccupancyArithmetic) : RemoteEndpoint :=
  BD_remote_from_approximation_dimensions BD_at_two
    (BD_predicted_upper_from_counts A) (BD_predicted_lower_from_occupancy B)

#print axioms BD_shell_cost_bound
#print axioms BD_predicted_upper_from_counts
#print axioms BD_REMOTE_CONDITIONAL
#check BD_REMOTE_CONDITIONAL

end
end BugeaudDurand.UpperCost
