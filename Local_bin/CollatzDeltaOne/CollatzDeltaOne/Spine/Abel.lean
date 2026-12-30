import CollatzDeltaOne.Spine.Raw

/-!
BX05. Pass from raw residue discrepancy to the signed predecessor
weight. The endpoint mark stays fixed as the right cutoff varies.
-/

namespace CollatzDeltaOne.Inverse
open CollatzAP
set_option autoImplicit false
set_option maxHeartbeats 1200000

private noncomputable def w (n : ℕ) : ℝ := 1 / (2 * (n : ℝ))

private theorem sum_step {m b j : ℕ} (hj : b ≤ j) (g : ℕ → Prop) :
    (∑ n ∈ sample m b (j+1) g, coeff n * w n) -
      (∑ n ∈ sample m b (j+1) g, coeff n) * w (j+1) =
    (∑ n ∈ sample m b j g, coeff n * w n) -
      (∑ n ∈ sample m b j g, coeff n) * w (j+1) := by
  classical
  by_cases hg : g (orbit (m/2) (j+1))
  · have hs : sample m b (j+1) g = insert (j+1) (sample m b j g) := by
      ext n
      simp only [sample, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert]
      by_cases hn : n = j+1
      · subst n
        simp [hg, hj, Nat.lt_succ_of_le hj]
      · have he : n ≤ j+1 ↔ n ≤ j := by omega
        simp only [he, hn, false_or]
    have hn : j+1 ∉ sample m b j g := by simp [sample]
    rw [hs, Finset.sum_insert hn, Finset.sum_insert hn]
    ring
  · have hs : sample m b (j+1) g = sample m b j g := by
      ext n
      simp only [sample, Finset.mem_filter, Finset.mem_Ioc]
      by_cases hn : n = j+1
      · subst n
        simp [hg]
      · rw [show n ≤ j+1 ↔ n ≤ j by omega]
    rw [hs]

/-- Abel's inequality in absolute value, including the endpoint term. -/
private theorem abel {m b c : ℕ} {A : ℝ} (hb : 0 < b) (hbc : b ≤ c)
    (g : ℕ → Prop)
    (h : ∀ j, b ≤ j → j ≤ c → |∑ n ∈ sample m b j g, coeff n| ≤ A) :
    |∑ n ∈ sample m b c g, coeff n * w n| ≤ A * w b := by
  let S (j : ℕ) := ∑ n ∈ sample m b j g, coeff n
  let W (j : ℕ) := ∑ n ∈ sample m b j g, coeff n * w n
  have aux : ∀ j, b ≤ j → j ≤ c →
      |W j - S j * w j| ≤ A * (w b - w j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      have hz : sample m b b g = ∅ := by simp [sample]
      simp [S,W,hz]
    | succ j hj ih =>
      intro hjc
      have hj' : j ≤ c := by omega
      have hp : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
      have hd : 0 ≤ w j - w (j+1) := by
        apply sub_nonneg.mpr
        unfold w
        apply one_div_le_one_div_of_le (mul_pos (by norm_num : (0 : ℝ) < 2) hp)
        push_cast
        linarith
      have hs : |S j| ≤ A := h j hj hj'
      have hi : W (j+1) - S (j+1) * w (j+1) = W j - S j * w (j+1) :=
        sum_step (m := m) hj g
      calc
        _ = |(W j - S j * w j) + S j * (w j - w (j+1))| := by
          rw [hi]
          congr 1
          ring
        _ ≤ |W j - S j * w j| + |S j * (w j - w (j+1))| := abs_add_le _ _
        _ ≤ A * (w b - w j) + A * (w j - w (j+1)) := by
          rw [abs_mul, abs_of_nonneg hd]
          exact add_le_add (ih hj') (mul_le_mul_of_nonneg_right hs hd)
        _ = _ := by ring
  have hc : 0 ≤ w c := by unfold w; positivity
  change |W c| ≤ A * w b
  calc
    _ = |(W c - S c * w c) + S c * w c| := by rw [sub_add_cancel]
    _ ≤ |W c - S c * w c| + |S c * w c| := abs_add_le _ _
    _ ≤ A * (w b - w c) + A * w c := by
      rw [abs_mul, abs_of_nonneg hc]
      exact add_le_add (aux c hbc le_rfl) (mul_le_mul_of_nonneg_right (h c hbc le_rfl) hc)
    _ = _ := by ring

/-- The nonzero correction is exactly 3/((2n-1)·2n). -/
private theorem coeff_error {n : ℕ} {B : ℝ} (hB : 0 < B) (hn : B ≤ n) :
    |d n - coeff n * w n| ≤ 3 / B^2 := by
  have hp : (0 : ℝ) < n := hB.trans_le hn
  have hp' : 0 < n := by exact_mod_cast hp
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hp')
  by_cases hr : n % 3 = 2
  · have hu : B ≤ 2 * (n : ℝ) - 1 := by linarith
    have hv : B ≤ 2 * (n : ℝ) := by linarith
    have h₁ := hB.trans_le hu
    have h₂ := hB.trans_le hv
    have he : d n - coeff n * w n = 3 / ((2 * (n : ℝ) - 1) * (2 * (n : ℝ))) := by
      simp only [d, coeff, w, if_pos hr]
      field_simp
      <;> ring
    rw [he, abs_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    rw [sq]
    exact mul_le_mul hu hv hB.le h₁.le
  · simp only [d, coeff, w, if_neg hr]
    have he : (0 : ℝ) - 1 / (2 * (n : ℝ)) - (0 - 1) * (1 / (2 * (n : ℝ))) = 0 := by
      ring
    rw [he, abs_zero]
    positivity

private theorem error_sum {m b c : ℕ} (hm : 4 ≤ m) (hb : 2^m ≤ b)
    (hc : c ≤ 2^(m+1)) (g : ℕ → Prop) :
    |∑ n ∈ sample m b c g, (d n - coeff n * w n)| ≤ 24 / ((m : ℝ) + 1)^3 := by
  classical
  have hsub : sample m b c g ⊆ Finset.Ioc b c := by
    unfold sample
    exact Finset.filter_subset _ _
  have hcard : (sample m b c g).card ≤ 2^m := by
    apply (Finset.card_le_card hsub).trans
    rw [Nat.card_Ioc]
    rw [pow_succ] at hc
    omega
  have hcard' : ((sample m b c g).card : ℝ) ≤ 2^m := by exact_mod_cast hcard
  calc
    _ ≤ ∑ n ∈ sample m b c g, |d n - coeff n * w n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ sample m b c g, (3 : ℝ) / ((2 : ℝ)^m)^2 := by
      apply Finset.sum_le_sum
      intro n hn
      have hh := hb.trans (Finset.mem_Ioc.mp (hsub hn)).1.le
      exact coeff_error (by positivity) (by exact_mod_cast hh)
    _ ≤ (2 : ℝ)^m * (3 / ((2 : ℝ)^m)^2) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard' (by positivity)
    _ = 24 / (8 * (2 : ℝ)^m) := by field_simp <;> ring
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (cube_le m hm)

theorem shell_of_raw (hr : Raw) : ShellMix := by
  obtain ⟨C,hC,h⟩ := hr
  refine ⟨C + 24, by positivity, ?_⟩
  intro m hm b c hb hbc hc g
  have hp : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hb' : (2 : ℝ)^m ≤ b := by exact_mod_cast hb
  have hw : w b ≤ 1 / (2 : ℝ)^m := by
    unfold w
    exact one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2^m) (by linarith)
  have ha := abel (m := m) (A := C * 2^m / ((m : ℝ) + 1)^3) hp hbc g
    (fun j hj hjc => h m hm b j hb hj (hjc.trans hc) g)
  have hw' : |∑ n ∈ sample m b c g, coeff n * w n| ≤ C / ((m : ℝ) + 1)^3 := by
    refine (ha.trans (mul_le_mul_of_nonneg_left hw (by positivity))).trans_eq ?_
    field_simp
    <;> ring
  have he := error_sum hm hb hc g
  rw [Finset.sum_sub_distrib] at he
  exact (abs_le.mpr ⟨by
    rw [add_div]
    linarith [(abs_le.mp hw').1, (abs_le.mp he).1], by
    rw [add_div]
    linarith [(abs_le.mp hw').2, (abs_le.mp he).2]⟩)

end CollatzDeltaOne.Inverse
