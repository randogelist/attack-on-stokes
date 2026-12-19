import PreLean.Spine.Admission.PAHVRBRExact

/-!
# Coefficient extraction for binomial responses

Subtracting a fixed prefix recovers any prescribed atom, including a zero
coefficient. The same limit holds for the finite reading with the exact
prefix subtracted.
-/

noncomputable section

namespace Secondgen.Admission

open Filter
open scoped Topology

/-- The first M atoms at stage N, evaluated with the exact gradient. -/
def brPrefix (p : Poly) (M N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range M, mangoldtBeta p.vars p n * ((1 + point n : ℝ) : ℂ) ^ N

theorem brExact_tail_limit (p : Poly) (M : ℕ) :
    Tendsto (fun N => (brExact p N - brPrefix p M N) / ((1 + point M : ℝ) : ℂ) ^ N)
      atTop (𝓝 (mangoldtBeta p.vars p M)) := by
  let b (n : ℕ) := if n < M then (0 : ℂ) else mangoldtBeta p.vars p n
  have hs (N : ℕ) : HasSum (fun n => b n * ((1 + point n : ℝ) : ℂ) ^ N)
      (brExact p N - brPrefix p M N) := by
    let f (n : ℕ) := mangoldtBeta p.vars p n * ((1 + point n : ℝ) : ℂ) ^ N
    let g (n : ℕ) := if n < M then f n else 0
    have hg : HasSum g (∑ n ∈ Finset.range M, g n) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      exact if_neg (fun h => hn (Finset.mem_range.mpr h))
    have he : (∑ n ∈ Finset.range M, g n) = brPrefix p M N :=
      Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn)
    rw [he] at hg
    refine ((ahvrBinomial_hasSum p.vars p N).sub hg).congr_fun ?_
    intro n
    by_cases hn : n < M <;> simp only [b, g, f, hn, if_true, if_false, zero_mul,
      sub_self, sub_zero]
  have hb : Summable (fun n => ‖b n‖) := by
    apply summable_norm_iff.mpr
    simpa only [pow_zero, mul_one] using (hs 0).summable
  have hx (n : ℕ) : 0 < 1 + point n :=
    add_pos_of_pos_of_nonneg zero_lt_one (point_mem n).1
  have hanti : StrictAnti (fun n => 1 + point n) := by
    intro i j hij
    exact add_lt_add_of_le_of_lt le_rfl (point_strictAnti hij)
  have ht := gp_leading_limit_of_strictAnti (fun n => 1 + point n) hx hanti
    b hb M (fun _ hn => if_pos hn)
  rw [show b M = mangoldtBeta p.vars p M from if_neg (lt_irrefl M)] at ht
  refine ht.congr' ?_
  filter_upwards with N
  rw [(hs N).tsum_eq]

theorem brRead_tail_limit (p : Poly) (M : ℕ) :
    Tendsto (fun N => (brRead p N - brPrefix p M N) / ((1 + point M : ℝ) : ℂ) ^ N)
      atTop (𝓝 (mangoldtBeta p.vars p M)) := by
  have he : Tendsto (fun N => brRead p N - brExact p N) atTop (𝓝 0) :=
    ahvrFiniteBinomial_error ahvrExplicitInput_accuracy p.vars p
  have ha : 1 < 1 + point M := lt_add_of_pos_right _ (by unfold point; positivity)
  have hd : Tendsto (fun N => (brRead p N - brExact p N) / ((1 + point M : ℝ) : ℂ) ^ N)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_div, norm_pow, Complex.norm_of_nonneg (zero_lt_one.trans ha).le] using
      he.norm.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ha)
  have ht := hd.add (brExact_tail_limit p M)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards with N
  rw [← add_div, sub_add_sub_cancel]

/-- The atom at 1 vanishes, so the first possible contribution comes from 2. -/
theorem brRead_div_five_four (p : Poly) :
    Tendsto (fun N => brRead p N / (5 / 4 : ℂ) ^ N)
      atTop (𝓝 (mangoldtBeta p.vars p 1)) := by
  have hz (N : ℕ) : brPrefix p 1 N = 0 := by
    rw [brPrefix, Finset.sum_range_one]
    simp [mangoldtBeta, ArithmeticFunction.vonMangoldt_apply_one]
  have h5 : ((1 + point 1 : ℝ) : ℂ) = 5 / 4 := by norm_num [point]
  simpa only [hz, sub_zero, h5] using brRead_tail_limit p 1

end Secondgen.Admission
