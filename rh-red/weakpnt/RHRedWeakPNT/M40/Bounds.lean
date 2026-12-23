import RHRedWeakPNT.M40.Bridge

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace GPArithmetic.M40.BridgeDraft
open GPArithmetic.M149 GPArithmetic.M40.RR

open Filter
open scoped Topology

def parity (q j : ℕ) : ℝ := if Even j then evenCount q else oddCount q

theorem d_nonneg (q : ℕ) : 0 ≤ d q := Nat.cast_nonneg _

theorem counts (q : ℕ) : 0 ≤ oddCount q ∧ oddCount q ≤ evenCount q ∧ evenCount q ≤ d q := by
  have h := d_nonneg q
  unfold evenCount oddCount
  split <;> refine ⟨?_,?_,?_⟩ <;> linarith

theorem parity_nonneg (q j : ℕ) : 0 ≤ parity q j := by
  obtain ⟨h,t,_⟩ := counts q
  unfold parity
  split
  · exact h.trans t
  · exact h

theorem parity_le (q j : ℕ) : parity q j ≤ d q := by
  obtain ⟨_,h,t⟩ := counts q
  unfold parity
  split
  · exact t
  · exact h.trans t

theorem majorant (q : ℕ) :
    HasSum (fun a : ℕ => d q / (((a : ℝ) + 2) * ((a : ℝ) + 1))) (d q) := by
  have hd := d_nonneg q
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun a => by positivity) _).mpr
  have he (N : ℕ) : (∑ a ∈ Finset.range N, d q / (((a : ℝ) + 2) * ((a : ℝ) + 1))) =
      d q - d q * (1 / ((N : ℝ) + 1)) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_succ, show (N : ℝ)+1+1 = N+2 by ring]
      field_simp
      <;> ring
  simp_rw [he]
  simpa only [mul_zero, sub_zero] using
    (tendsto_const_nhds (x := d q)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_mul (d q))

theorem tail_bounds (q : ℕ) {y : ℝ} (hy : 1 ≤ y) : 0 ≤ tail q y ∧ tail q y ≤ d q := by
  let f (a : ℕ) := parity q (a+2) * (1 - (y⁻¹)^(a+1)) / (((a : ℝ)+2) * (a+1))
  have hi : 0 ≤ y⁻¹ := inv_nonneg.mpr (by linarith)
  have hlo (a : ℕ) : 0 ≤ f a := by
    exact div_nonneg (mul_nonneg (parity_nonneg _ _)
      (sub_nonneg.mpr (pow_le_one₀ hi (inv_le_one_of_one_le₀ hy)))) (by positivity)
  have hhi (a : ℕ) : f a ≤ d q / (((a : ℝ)+2) * (a+1)) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (mul_le_of_le_one_right (parity_nonneg _ _) (sub_le_self _ (pow_nonneg hi _))).trans
      (parity_le _ _)
  have h := majorant q
  have hf : Summable f := Summable.of_nonneg_of_le hlo hhi h.summable
  exact ⟨tsum_nonneg hlo, (hf.tsum_le_tsum hhi h.summable).trans_eq h.tsum_eq⟩

variable {q : ℕ} [NeZero q]

theorem on_line (hg : DirichletLZerosOnLine) (z : StripZero q) :
    zeroLocation z = line (zeroLocation z).im := by
  apply Complex.ext
  · exact hg q z.val.1 z.val.2 z.property.1 z.property.2.1 z.property.2.2
  · rfl

theorem pole_line (hg : DirichletLZerosOnLine) (s : ℕ) (z : StripZero q) :
    pole s z = (GPArithmetic.M149.multiplicity z : ℝ) * poisson s (zeroLocation z).im := by
  rw [poisson_eq, Complex.ofReal_natCast, ← on_line hg]
  rfl

theorem small_pole (hg : DirichletLZerosOnLine) (z : StripZero q) :
    0 ≤ pole 1 z ∧ pole 1 z ≤ 3 * pole 2 z := by
  rw [pole_line hg, pole_line hg, mul_left_comm (3:ℝ)]
  have he (t : ℝ) : 0 ≤ poisson 1 t ∧ poisson 1 t ≤ 3 * poisson 2 t := by
    constructor
    · norm_num [poisson] <;> positivity
    · norm_num [poisson]
      field_simp
      <;> nlinarith [sq_nonneg t]
  simp only [Nat.cast_one, Nat.cast_ofNat]
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (he _).1,
    mul_le_mul_of_nonneg_left (he _).2 (Nat.cast_nonneg _)⟩

theorem two_sum (hl : LevelSamples) (hq : 2 ≤ q) :
    HasSum (pole (q := q) 2) (W q / 2) := by
  have ha : arch q 0 = J q / 2 := by norm_num [arch,shift] <;> ring
  have h := hl q hq 0
  rw [ha, show shift 0 = 2 by rfl, prime_at_two,
    show J q / 2 - -primitiveSlope q = W q / 2 by unfold W; ring] at h
  exact h

theorem u_summable (hg : DirichletLZerosOnLine) (hl : LevelSamples) (hq : 2 ≤ q) :
    Summable (pole (q := q) 1) :=
  Summable.of_nonneg_of_le (fun z => (small_pole hg z).1)
    (fun z => (small_pole hg z).2) (((two_sum hl hq).mul_left 3).summable)

theorem mass_constants (hg : DirichletLZerosOnLine) (hl : LevelSamples) (hq : 2 ≤ q) :
    0 ≤ u q ∧ u q ≤ 3 * (W q / 2) ∧ W q ≤ J q ∧ J q ≤ 3 + d q * Real.log q := by
  have hm := (two_sum hl hq).mul_left 3
  have hi := (u_summable hg hl hq).tsum_le_tsum (fun z => (small_pole hg z).2) hm.summable
  rw [hm.tsum_eq] at hi
  refine ⟨tsum_nonneg (fun z => (small_pole hg z).1), hi, ?_, ?_⟩
  · unfold W
    linarith [primitiveSlope_nonpos q]
  · have hy : 0 ≤ gammaMean q := by
      unfold gammaMean
      split <;> linarith [gammaLower, Real.log_two_gt_d9]
    have hn := mul_nonneg (d_nonneg q) hy
    have hc := conductorTotal_le q
    have hlog := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega))
    unfold J d
    unfold d at hn
    linarith

theorem fixed_bounds (hg : DirichletLZerosOnLine) (hl : LevelSamples) : Bounds := by
  intro q inst hq
  have hd : 1 ≤ d q := by
    unfold d
    exact_mod_cast Nat.totient_pos.mpr (show 0 < q by omega)
  have hlq := Real.log_nonneg (show (1:ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega))
  have hdl := mul_nonneg (d_nonneg q) hlq
  obtain ⟨hu,hu',hw,hj⟩ := mass_constants hg hl hq
  obtain ⟨ho,hoe,he⟩ := counts q
  refine ⟨?_,?_,?_⟩
  · unfold k
    rw [abs_le]
    constructor <;> linarith
  · unfold b
    rw [abs_le]
    constructor <;> linarith
  · intro y hy
    have hy1 : 1 ≤ y := by linarith
    have hsy : 1 ≤ Real.sqrt y := by simpa using Real.sqrt_le_sqrt hy1
    have hly := Real.log_nonneg hy1
    have hly' : Real.log y ≤ 2 * (Real.sqrt y - 1) := by
      have hh := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt y by linarith)
      rw [Real.log_sqrt (by linarith : 0 ≤ y)] at hh
      linarith
    have hmul := mul_le_mul (hoe.trans he) (show Real.log y + 1 ≤ 2 * Real.sqrt y by linarith)
      (by linarith) (d_nonneg q)
    have hpos := mul_nonneg ho (show 0 ≤ Real.log y + 1 by linarith)
    obtain ⟨ht, ht'⟩ := tail_bounds q hy1
    have hs := mul_le_mul_of_nonneg_left hsy (d_nonneg q)
    have hs' := mul_le_mul_of_nonneg_left hsy hdl
    unfold remTerm Bstar
    rw [abs_le]
    constructor <;> linarith

#print axioms fixed_bounds

end GPArithmetic.M40.BridgeDraft
end
