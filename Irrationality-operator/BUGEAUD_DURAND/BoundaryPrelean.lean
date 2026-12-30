import BUGEAUD_DURAND.LowerMergePrelean
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Boundary t=2 is a native Cantor/Dirichlet identity.
The only arithmetic research inputs belong to the t>2 branches.
Source-only PreLean; no imported Cantor dimension theorem. -/
namespace BugeaudDurand.Boundary

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology BigOperators
open OMA.S_bugeaud_durand_cantor_irrationality_exponents
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.Grid
open BugeaudDurand.GoodTail BugeaudDurand.Frostman BugeaudDurand.Contraction
open BugeaudDurand.IntrinsicMeasure BugeaudDurand.LowerSupport
open BugeaudDurand.LowerMerge

noncomputable section

def ratPair (q : ℚ) : ℤ × ℤ := (q.num,q.den)

theorem BD_ratPair_injective : Function.Injective ratPair := by
  intro q r h
  have hn : q.num = r.num := congrArg Prod.fst h
  have hd : (q.den:ℤ) = (r.den:ℤ) := congrArg Prod.snd h
  calc
    q = Rat.divInt q.num (q.den:ℤ) := (Rat.num_divInt_den q).symm
    _ = Rat.divInt r.num (r.den:ℤ) := by rw [hn,hd]
    _ = r := Rat.num_divInt_den r

/-- Attach the actual Mathlib Dirichlet theorem to the literal remote
reduced integer-pair predicate. -/
theorem BD_dirichlet_witnesses {x : ℝ} (hi : Irrational x) :
    (rationalWitnesses x 2).Infinite := by
  have h := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hi
  apply Set.infinite_of_injOn_mapsTo BD_ratPair_injective.injOn _ h
  intro q hq
  have hqR : (0:ℝ) < q.den := by exact_mod_cast q.pos
  refine ⟨?_,?_,?_⟩
  · change (0:ℤ) < (q.den:ℤ)
    exact_mod_cast q.pos
  · change Int.gcd q.num (q.den:ℤ) = 1
    simpa [Int.gcd,Nat.Coprime] using q.reduced
  · change |x-(q.num:ℝ)/((q.den:ℤ):ℝ)| < (((q.den:ℤ):ℝ))^(-(2:ℝ))
    rw [Int.cast_natCast, ← Rat.cast_def, Real.rpow_neg hqR.le, Real.rpow_two]
    simpa only [Set.mem_setOf_eq,one_div] using hq

theorem BD_stratum_two_exact : exponentStratum 2 = cantorSet ∩ rationalRangeᶜ := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1,hx.2.1⟩
  · intro hx
    exact ⟨hx.1,hx.2,BD_positive_exponent_le x 2 (by norm_num)
      (BD_dirichlet_witnesses hx.2)⟩

theorem BD_radius_antitone : Antitone cylinderRadius := by
  apply antitone_nat_of_succ_le
  intro n
  linarith [BD_radius_step n,BD_cylinderRadius_pos (n+1)]

theorem BD_cylinder_ediam {n : ℕ} (a : Word n) :
    Metric.ediam (cylinderInterval a) = ENNReal.ofReal (cylinderRadius n) := by
  rw [cylinderInterval,Real.ediam_Icc]
  congr 1
  ring

theorem BD_radius_power (d : ℝ) (n : ℕ) :
    cylinderRadius n ^ d = ((3:ℝ)^(-d))^n := by
  rw [← BD_threshold_radius]
  unfold threshold
  rw [BD_weight_zero_pow,← inv_pow,← Real.rpow_neg (by norm_num : (0:ℝ)≤3)]

theorem BD_cantor_geometric_ratio (d : ℝ) (hd : δ < d) :
    2*(3:ℝ)^(-d) < 1 := by
  have hlog : 0 < Real.log (3:ℝ) := Real.log_pos (by norm_num)
  have he : δ*Real.log 3 = Real.log 2 := by
    unfold δ
    exact div_mul_cancel₀ _ (ne_of_gt hlog)
  have hmul := mul_lt_mul_of_pos_right hd hlog
  rw [he] at hmul
  have hpow : (2:ℝ) < (3:ℝ)^d := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3), ← Real.exp_log (by norm_num : (0:ℝ)<2)]
    exact Real.exp_lt_exp.mpr (by linarith only [hmul])
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤3), ← div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.rpow_pos_of_pos (by norm_num) d)).mpr (by simpa using hpow)

/-- The literal sum of all 2^n ternary cover intervals. -/
theorem BD_cantor_cover_cost (n : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    (∑ w : Word n, Metric.ediam (cylinderInterval w)^d) =
      ENNReal.ofReal (2*(3:ℝ)^(-d))^n := by
  classical
  have he (w : Word n) :
      Metric.ediam (cylinderInterval w)^d =
        ENNReal.ofReal (((3:ℝ)^(-d))^n) := by
    rw [BD_cylinder_ediam,ENNReal.ofReal_rpow_of_nonneg
      (BD_cylinderRadius_pos n).le hd, BD_radius_power]
  simp_rw [he]
  have hc : Fintype.card (Word n) = 2^n := by
    simp [Word,Fintype.card_fun]
  rw [Finset.sum_const,Finset.card_univ,hc,nsmul_eq_mul]
  push_cast
  rw [ENNReal.ofReal_pow (by positivity : 0 ≤ (3:ℝ)^(-d)),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),mul_pow]
  norm_num

theorem BD_cantor_hausdorff_zero (d : ℝ) (hd : δ < d) :
    Measure.hausdorffMeasure d cantorSet = 0 := by
  have hd0 : 0 ≤ d := (BD_delta_pos_lt_one.1.trans hd).le
  let r : ℕ → ENNReal := fun n => ENNReal.ofReal (cylinderRadius n)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r] using ENNReal.tendsto_ofReal BD_radius_tends_zero
  have hra : Antitone r := fun _ _ hab => ENNReal.ofReal_le_ofReal (BD_radius_antitone hab)
  let ρ := ENNReal.ofReal (2*(3:ℝ)^(-d))
  have hρ : ρ < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (BD_cantor_geometric_ratio d hd)
  refine BD_geometric_tail_hausdorff_zero d cantorSet (fun n (w : Word n) => cylinderInterval w)
    r hr hra ?_ ?_ 1 ρ (by simp) hρ ?_
  · intro n w
    exact le_of_eq (BD_cylinder_ediam w)
  · intro N x hx
    obtain ⟨w,hw⟩ := Set.mem_iUnion.mp (BD_cantor_prefix_cover N hx)
    exact Set.mem_iUnion.mpr ⟨⟨0,by simpa using w⟩,by simpa using hw⟩
  · intro n
    rw [BD_cantor_cover_cost n d hd0,one_mul]

/-- The upper bound for the full Cantor set follows from the actual
ternary cover, not from a hypothesized boundary identity. -/
theorem BD_cantor_dim_upper : dimH cantorSet ≤ ENNReal.ofReal δ := by
  apply BD_le_ofReal_of_intermediate
  intro d hd
  have hd0 : 0 ≤ d := (BD_delta_pos_lt_one.1.trans hd).le
  let e : ℝ≥0 := ⟨d,hd0⟩
  have h := BD_dimH_le_from_null cantorSet e (BD_cantor_hausdorff_zero d hd)
  rw [← ENNReal.ofReal_coe_nnreal] at h
  exact h

theorem BD_predicted_two : predictedDim 2 = ENNReal.ofReal δ := by
  unfold predictedDim
  have hd := BD_delta_pos_lt_one.1
  have he : δ+2/(2:ℝ)-1 = δ := by ring
  rw [he,max_eq_right (by linarith)]

theorem BD_at_two : dimH (exponentStratum 2) = predictedDim 2 := by
  rw [BD_stratum_two_exact,BD_predicted_two]
  exact le_antisymm ((dimH_mono Set.inter_subset_left).trans BD_cantor_dim_upper)
    BD_cantor_irrational_dim_lower

#print axioms BD_dirichlet_witnesses
#print axioms BD_cantor_cover_cost
#print axioms BD_cantor_dim_upper
#print axioms BD_at_two

end
end BugeaudDurand.Boundary
