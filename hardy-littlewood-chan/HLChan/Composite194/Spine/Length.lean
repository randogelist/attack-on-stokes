import HLChan.Composite194.Spine.Grid
import HLChan.Composite194.Spine.Translation

/-! Uniform comparison of Chan moments with the next square length. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped Classical

namespace MasterPackage.HardyLittlewood.Composite194

/-- Eliminate an arbitrary linear main term by scaling the longer sum. -/
private theorem interpolate_error {x y a d M : ℝ} (s : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : 0 < y) (hM : 0 ≤ M)
    (ha : 0 ≤ a) (ha' : a ≤ x * M) (hd : 0 ≤ d) (hd' : d ≤ (y - x) * M) :
    (a - x * s) ^ 2 ≤ 2 * (a + d - y * s) ^ 2 + 2 * (y - x) ^ 2 * M ^ 2 := by
  let u := x / y
  have hu : 0 ≤ u := div_nonneg hx hy.le
  have hu' : u ≤ 1 := (div_le_one hy).mpr hxy
  have he : u * y = x := div_mul_cancel₀ x hy.ne'
  have hpos : 0 ≤ (y - x) * M := mul_nonneg (sub_nonneg.mpr hxy) hM
  have ha₀ := mul_nonneg (sub_nonneg.mpr hu') ha
  have hd₀ := mul_nonneg hu hd
  have ha₁ : (1 - u) * a ≤ (y - x) * M := by
    calc
      _ ≤ (1 - u) * (x * M) := mul_le_mul_of_nonneg_left ha' (sub_nonneg.mpr hu')
      _ = (u * y - u * x) * M := by rw [he]; ring
      _ = u * ((y - x) * M) := by ring
      _ ≤ _ := mul_le_of_le_one_left hpos hu'
  have hd₁ : u * d ≤ (y - x) * M := (mul_le_of_le_one_left hd hu').trans hd'
  let r := (1 - u) * a - u * d
  have hr : r ^ 2 ≤ ((y - x) * M) ^ 2 := by
    have hp : 0 ≤ (y - x) * M + r := by
      unfold r
      linarith only [ha₀, hd₁]
    have hn : 0 ≤ (y - x) * M - r := by
      unfold r
      linarith only [ha₁, hd₀]
    nlinarith only [mul_nonneg hn hp]
  have hu₂ : u ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ hu hu' 2
  have hs : (u * (a + d - y * s)) ^ 2 ≤ (a + d - y * s) ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hu₂
  have hsplit : a - x * s = u * (a + d - y * s) + r := by
    calc
      a - x * s = a - (u * y) * s := by rw [he]
      _ = _ := by unfold r; ring
  rw [hsplit]
  nlinarith only [hr, hs, sq_nonneg (u * (a + d - y * s) - r)]

private theorem length_sum {f : ℕ → ℝ} {M : ℝ} (S : Finset ℕ)
    (hf : ∀ n ∈ S, 0 ≤ f n ∧ f n ≤ M) :
    0 ≤ ∑ n ∈ S, f n ∧ (∑ n ∈ S, f n) ≤ (S.card : ℝ) * M := by
  refine ⟨Finset.sum_nonneg (fun n hn => (hf n hn).1), ?_⟩
  calc
    _ ≤ ∑ _n ∈ S, M := Finset.sum_le_sum (fun n hn => (hf n hn).2)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

private theorem length_point {k x : ℕ} {s : Finset ℕ} (hx : 5 ≤ x)
    (hs : s ⊆ Finset.range x) (hc : s.card = k) :
    chanError ⟨s⟩ x ^ 2 ≤ 2 * chanError ⟨s⟩ (upperRoot x ^ 2) ^ 2 +
      (x : ℝ) * (32 * (2 : ℝ) ^ (2 * k) * Real.log (x : ℝ) ^ (2 * k)) := by
  let Y := upperRoot x ^ 2
  let M := (2 * Real.log (x : ℝ)) ^ k
  let f := fun n : ℕ => (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1)
  have hspec : x ≤ Y ∧ Y ≤ 4 * x := root_spec x (by omega)
  obtain ⟨hy, hy'⟩ := hspec
  have hx5 : (5 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : 0 < (x : ℝ) := by linarith
  have hxy : (x : ℝ) ≤ Y := by exact_mod_cast hy
  have hlog : Real.log (5 * (x : ℝ)) ≤ 2 * Real.log (x : ℝ) := by
    rw [Real.log_mul (by norm_num : (5 : ℝ) ≠ 0) hx0.ne']
    linarith only [Real.log_le_log (by norm_num) hx5]
  have hlog0 : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by linarith)
  have hM : 0 ≤ M :=
    pow_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hlog0) k
  have hf (n : ℕ) (hn : n ≤ Y) : 0 ≤ f n ∧ f n ≤ M := by
    unfold f
    rw [mangoldt_forms]
    refine ⟨Finset.prod_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg), ?_⟩
    calc
      _ ≤ ∏ _h ∈ s, (2 * Real.log (x : ℝ)) := by
        apply Finset.prod_le_prod (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        intro h hh
        have hlt := Finset.mem_range.mp (hs hh)
        have hle : n + 1 + h ≤ 5 * x := by omega
        have hle' : ((n + 1 + h : ℕ) : ℝ) ≤ 5 * (x : ℝ) := by exact_mod_cast hle
        exact (ArithmeticFunction.vonMangoldt_le_log (n := n + 1 + h)).trans
          ((Real.log_le_log (by positivity) hle').trans hlog)
      _ = M := by rw [Finset.prod_const, hc]
  let A := Finset.Icc 1 x
  let D := Finset.Icc (x + 1) Y
  have hA := length_sum (f := f) (M := M) A
    (fun n hn => hf n ((Finset.mem_Icc.mp hn).2.trans hy))
  have hD := length_sum (f := f) (M := M) D
    (fun n hn => hf n (Finset.mem_Icc.mp hn).2)
  have hAc : A.card = x := by simp [A, Nat.card_Icc]
  have hDc : D.card = Y - x := by unfold D; rw [Nat.card_Icc]; omega
  rw [hAc] at hA
  rw [hDc, Nat.cast_sub hy] at hD
  have hunion : Finset.Icc 1 Y = A ∪ D := by
    ext n
    simp only [A, D, Finset.mem_union, Finset.mem_Icc]
    omega
  have hdis : Disjoint A D := by
    rw [Finset.disjoint_left]
    intro n ha hd
    have hna := (Finset.mem_Icc.mp ha).2
    have hnd := (Finset.mem_Icc.mp hd).1
    omega
  have hgap : ((Y : ℝ) - x) ^ 2 ≤ 16 * (x : ℝ) := by
    have hnear : Y ≤ x + 2 * upperRoot x := root_near x
    have hgapn : (Y - x) ^ 2 ≤ 16 * x := by
      calc
        _ ≤ (2 * upperRoot x) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * Y := by unfold Y; ring
        _ ≤ 16 * x := by omega
    rw [← Nat.cast_sub hy]
    exact_mod_cast hgapn
  change ((∑ n ∈ A, f n) - (x : ℝ) * (ShiftPattern.mk s).singularSeries) ^ 2 ≤
    2 * ((∑ n ∈ Finset.Icc 1 Y, f n) - (Y : ℝ) * (ShiftPattern.mk s).singularSeries) ^ 2 + _
  rw [hunion, Finset.sum_union hdis]
  refine (interpolate_error (ShiftPattern.mk s).singularSeries hx0.le hxy (hx0.trans_le hxy)
    hM hA.1 hA.2 hD.1 hD.2).trans (add_le_add le_rfl ?_)
  calc
    2 * ((Y : ℝ) - x) ^ 2 * M ^ 2 ≤ 2 * (16 * (x : ℝ)) * M ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap (by norm_num)) (sq_nonneg _)
    _ = _ := by
      unfold M
      rw [← pow_mul, Nat.mul_comm k 2, mul_pow]
      ring

/-- The constant and the length threshold are independent of the width. -/
theorem length_control (k : ℕ) (_hk : 2 ≤ k) (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → B ≤ x →
      chanMoment k x B ≤ 2 * chanMoment k (upperRoot x ^ 2) B +
        C * (x : ℝ) ^ (1 + ε) * (B : ℝ) ^ k := by
  have hf : 0 < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  refine ⟨k.factorial, hf, ?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℕ),
    ChanEndpoints.absorb_log_power (2 * k) (32 * (2 : ℝ) ^ (2 * k)) he] with x hx hlog
  intro B _ hB
  let T := (Finset.range B).powersetCard k
  have hc : T.card ≤ B ^ k := by
    unfold T
    rw [Finset.card_powersetCard, Finset.card_range]
    exact Nat.choose_le_pow B k
  have hc' : (T.card : ℝ) ≤ (B : ℝ) ^ k := by exact_mod_cast hc
  have hx0 : 0 < (x : ℝ) := by
    exact_mod_cast (show 0 < x by omega)
  have hsum : (∑ s ∈ T, chanError ⟨s⟩ x ^ 2) ≤
      2 * (∑ s ∈ T, chanError ⟨s⟩ (upperRoot x ^ 2) ^ 2) +
        (B : ℝ) ^ k * (x : ℝ) ^ (1 + ε) := by
    calc
      _ ≤ ∑ s ∈ T, (2 * chanError ⟨s⟩ (upperRoot x ^ 2) ^ 2 + (x : ℝ) ^ (1 + ε)) := by
        apply Finset.sum_le_sum
        intro s hm
        obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hm
        refine (length_point hx (hsub.trans (Finset.range_mono hB)) hcard).trans ?_
        apply add_le_add le_rfl
        rw [Real.rpow_add hx0, Real.rpow_one]
        exact mul_le_mul_of_nonneg_left hlog hx0.le
      _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' (by positivity))
  unfold chanMoment
  exact (mul_le_mul_of_nonneg_left hsum hf.le).trans_eq (by unfold T; ring)

end MasterPackage.HardyLittlewood.Composite194
