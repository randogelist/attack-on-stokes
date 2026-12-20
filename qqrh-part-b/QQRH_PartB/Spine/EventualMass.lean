import QQRH_PartB.Spine.Assembly
import RHRed.Mass
import QQRH_PartB.Spine.LowHeight

/-!
The transfer only needs eventual vanishing of the score. Use the existing
uniform box bound, without a numerical value for its constant. The separate
low-height input is discharged by the project theta estimate in LowHeight.
-/
namespace QQRHPrimeRootArithmetic.PartB
open RHRed.Box PrimeSeedAdmissibility
noncomputable section

private theorem mass_nonneg (z : ℂ) : 0 ≤ weight z :=
  div_nonneg (div_nonneg (mult_nonneg z) (norm_nonneg _)) (norm_nonneg _)

/-- The same constant works for partial supports at arbitrary real heights. -/
theorem finite_box_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (T : ℝ) (s : Finset ℂ), boxSupport T s →
      (∑ z ∈ s, weight z) ≤ B := by
  classical
  obtain ⟨B,hB,hbox⟩ := bounded_mass
  refine ⟨B,hB,?_⟩
  intro T s hs
  have ht : 2 ≤ max 2 T := le_max_left _ _
  refine le_trans ?_ (hbox _ ht)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz
    obtain ⟨h0,h1,hi,hL⟩ := (hs z hz).1
    exact (zeros_finite ht).mem_toFinset.mpr
      ⟨h0,h1,hi.trans_le (le_max_right _ _),hL⟩
  · intro z _ _
    exact mass_nonneg z

private theorem product_le_distance {T : ℝ} {z : ℂ}
    (hz : z ∈ zeros T) (hi : 1 < |z.im|) :
    ‖z‖ * ‖z + 1‖ ≤ 5 * distanceTerm z := by
  obtain ⟨h0,h1,_,_⟩ := hz
  have him : 1 ≤ z.im ^ 2 := by
    have h := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hi.le
    simpa only [← sq, sq_abs, one_pow] using h
  have ha : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;> ring
  have hb : ‖z + 1‖ ^ 2 = (z.re + 1) ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero] <;> ring
  have hc : z.re ^ 2 ≤ z.re := by
    linarith only [mul_nonneg h0.le (sub_nonneg.mpr h1.le)]
  unfold distanceTerm
  linarith only [h1, him, ha, hb, hc, sq_nonneg (‖z‖ - ‖z + 1‖)]

/-- Pointwise decay in the score index, uniformly over the height and width. -/
theorem scaled_mode_le (L : LowHeightExclusion) {m : ℕ} {X t T : ℝ}
    (hX : 4 ≤ X) (ht : (m : ℝ) ≤ t) {z : ℂ} (hz : z ∈ zeros T) :
    (m : ℝ) * modeBound X t z ≤ 10 * weight z := by
  have hi := L T z hz
  have ha : 0 < ‖z‖ := lt_of_lt_of_le (zero_lt_one.trans hi) (Complex.abs_im_le_norm z)
  have hb : 0 < ‖z + 1‖ := by
    refine lt_of_lt_of_le ?_ (Complex.re_le_norm (z + 1))
    rw [Complex.add_re, Complex.one_re]
    exact add_pos hz.1 zero_lt_one
  have hprod := product_le_distance hz hi
  have hn : 0 ≤ distanceTerm z := by
    linarith [mul_nonneg ha.le hb.le]
  have htime : (m : ℝ) * (‖z‖ * ‖z + 1‖) ≤ 5 * Real.exp (t * distanceTerm z) := by
    have h₁ := mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
    have h₂ := mul_le_mul_of_nonneg_right ht hn
    linarith only [h₁, h₂, Real.add_one_le_exp (t * distanceTerm z)]
  have hratio : X ^ z.re / Real.sqrt X ≤ 2 :=
    (div_le_iff₀ (Real.sqrt_pos.2 (by linarith : 0 < X))).mpr (cap hX hz)
  have hcancel : weight z * (‖z‖ * ‖z + 1‖) = mult z := by
    unfold weight
    field_simp <;> ring
  unfold modeBound
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  calc
    _ ≤ (m : ℝ) * (mult z * 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hratio (mult_nonneg _))
        (Nat.cast_nonneg _)
    _ = (2 * weight z) * ((m : ℝ) * (‖z‖ * ‖z + 1‖)) := by
      rw [← hcancel]
      ring
    _ ≤ (2 * weight z) * (5 * Real.exp (t * distanceTerm z)) :=
      mul_le_mul_of_nonneg_left htime (mul_nonneg (by norm_num) (mass_nonneg _))
    _ = _ := by ring

/-- This conclusion is independent of the exact paired xi mass constant. -/
theorem raw_eventually_small (L : LowHeightExclusion) (G : PrimeGaussian) :
    ∃ N : ℕ, 1024 ≤ N ∧ ∀ m : ℕ, N ≤ m → ∀ h ∈ widths m, ∀ b : Bool,
      |raw m h b| ≤ 11 / 32 + 1 / 40 := by
  obtain ⟨B,_,hB⟩ := finite_box_bound
  obtain ⟨k,hk⟩ := exists_nat_ge (400 * B)
  refine ⟨max 1024 k,le_max_left _ _,?_⟩
  intro m hm h hh b
  have hm₀ : 1024 ≤ m := le_trans (le_max_left _ _) hm
  have hmk : k ≤ m := le_trans (le_max_right _ _) hm
  have hm' : (1024 : ℝ) ≤ m := by exact_mod_cast hm₀
  have hmB : 400 * B ≤ m := le_trans hk (by exact_mod_cast hmk)
  have hX : 4 ≤ Real.exp (center m h b) := by
    have hsq : (3 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
    have hy : (m : ℝ) ^ 2 ≤ center m h b := by
      cases b <;> simp [center, centerParam] <;>
        first | positivity | (apply le_add_of_nonneg_right; positivity)
    exact le_trans (by linarith : 4 ≤ center m h b + 1) (Real.add_one_le_exp _)
  have ht : (m : ℝ) ≤ heatTime h := by
    have hnat : 4 * m ≤ h ^ 2 := (Finset.mem_filter.mp hh).2.2.1
    have hsq : (4 : ℝ) * m ≤ (h : ℝ) ^ 2 := by exact_mod_cast hnat
    unfold heatTime timeParam
    push_cast
    linarith
  obtain ⟨T,s,hs,hraw⟩ := G m hm₀ h hh b
  refine hraw.trans (add_le_add le_rfl ?_)
  apply le_of_mul_le_mul_left _ (by linarith : (0 : ℝ) < m)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ z ∈ s, 10 * weight z :=
      Finset.sum_le_sum fun z hz => scaled_mode_le L hX ht (hs z hz).1
    _ = 10 * ∑ z ∈ s, weight z := by rw [Finset.mul_sum]
    _ ≤ _ := by linarith only [hB T s hs, hmB]

theorem eventual_score_zero (R : TermRounding) (L : LowHeightExclusion)
    (G : PrimeGaussian) :
    ∃ N : ℕ, 1024 ≤ N ∧ ∀ m : ℕ, N ≤ m → score m = 0 := by
  obtain ⟨N,hN,hraw⟩ := raw_eventually_small L G
  refine ⟨N,hN,?_⟩
  intro m hm
  apply score_eq_zero
  intro h hh b
  have h₁ := rounding_le R (hN.trans hm) hh b
  have hs : (0 : ℝ) ≤ scale m := Nat.cast_nonneg _
  have h₂ := mul_le_mul_of_nonneg_left (hraw m hm h hh b) hs
  have h₃ := abs_add_le ((sample m h b : ℝ) - (scale m : ℝ) * raw m h b)
    ((scale m : ℝ) * raw m h b)
  rw [sub_add_cancel, abs_mul (scale m : ℝ), abs_of_nonneg hs] at h₃
  have he : |(sample m h b : ℝ)| ≤ (scale m : ℝ) := by
    linarith only [h₁,h₂,h₃,hs]
  have hi : |sample m h b| ≤ (scale m : ℤ) := by exact_mod_cast he
  rw [← Int.natCast_natAbs] at hi
  exact_mod_cast hi

private theorem chain_above_index (n : ℕ) : n ≤ primeChain 5 n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h := primeChain_step_gt (p := 5) (by decide) (by decide) n
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

theorem factor16_of_height (R : TermRounding) (L : LowHeightExclusion)
    (G : PrimeGaussian) : PrimeRootFactor16 score := by
  obtain ⟨N,hN,hs⟩ := eventual_score_zero R L G
  intro k
  let n := max k N
  have hn : N ≤ n := le_max_right _ _
  have hp : N ≤ primeChain 5 n := hn.trans (chain_above_index _)
  have hq : N ≤ primeChain 5 (n+1) :=
    hn.trans ((Nat.le_succ n).trans (chain_above_index _))
  refine ⟨n,le_max_left _ _,hN.trans hp,?_⟩
  rw [hs _ hq, hs _ hp]
  simp

end
end QQRHPrimeRootArithmetic.PartB
