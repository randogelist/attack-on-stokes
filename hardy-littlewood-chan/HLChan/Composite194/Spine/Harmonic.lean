import HLChan.Composite194.Spine.Norm

/-!
Rational upper approximations for the logarithmic weights. The error for
one logarithm telescopes from the reciprocal at the lower endpoint to the
reciprocal at the upper endpoint. The roughness cutoff is unchanged.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

namespace MasterPackage.HardyLittlewood.Composite194

/-- N consecutive reciprocal terms starting at R. -/
def harmonicPart (R N : ℕ) : ℚ :=
  ∑ j ∈ Finset.range N, (1 : ℚ) / ((R + j : ℕ) : ℚ)

/-- A finite rational approximation using the interval [R, mR). -/
def ratLog (R m : ℕ) : ℚ :=
  harmonicPart R (m * R - R)

/-- Rational version of the original Chan logarithmic product. -/
def ratWeight (R : ℕ) (s : Finset ℕ) (x n : ℕ) : ℚ :=
  if ChanEndpoints.cut x < n then ∏ h ∈ s, ratLog R (n + 1 + h) else 0

private theorem log_step {y : ℝ} (hy : 0 < y) :
    Real.log (y + 1) - Real.log y ≤ 1 / y ∧
      1 / (y + 1) ≤ Real.log (y + 1) - Real.log y := by
  have hp : 0 < y + 1 := by positivity
  have hu := Real.log_le_sub_one_of_pos (div_pos hp hy)
  have hl := Real.log_le_sub_one_of_pos (div_pos hy hp)
  rw [Real.log_div hp.ne' hy.ne',
    show (y + 1) / y - 1 = 1 / y by field_simp <;> ring] at hu
  rw [Real.log_div hy.ne' hp.ne',
    show y / (y + 1) - 1 = -(1 / (y + 1)) by field_simp <;> ring] at hl
  exact ⟨hu, by linarith only [hl]⟩

private theorem harmonicPart_succ (R N : ℕ) :
    (harmonicPart R (N + 1) : ℝ) =
      (harmonicPart R N : ℝ) + 1 / ((R + N : ℕ) : ℝ) := by
  unfold harmonicPart
  rw [Finset.sum_range_succ, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]

private theorem harmonicPart_bounds {R : ℕ} (hR : 0 < R) (N : ℕ) :
    Real.log ((R + N : ℕ) : ℝ) - Real.log (R : ℝ) ≤ (harmonicPart R N : ℝ) ∧
    (harmonicPart R N : ℝ) ≤ Real.log ((R + N : ℕ) : ℝ) - Real.log (R : ℝ) +
      1 / (R : ℝ) - 1 / ((R + N : ℕ) : ℝ) := by
  induction N with
  | zero => simp [harmonicPart]
  | succ N ih =>
      have h := log_step (y := ((R + N : ℕ) : ℝ)) (by positivity)
      have hn : ((R + (N + 1) : ℕ) : ℝ) = ((R + N : ℕ) : ℝ) + 1 := by
        rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one]
      simp only [Nat.succ_eq_add_one N, hn, harmonicPart_succ]
      constructor
      · linarith only [ih.1, h.1]
      · linarith only [ih.2, h.2]

theorem ratLog_bounds {R m : ℕ} (hR : 0 < R) (hm : 0 < m) :
    Real.log (m : ℝ) ≤ (ratLog R m : ℝ) ∧
      (ratLog R m : ℝ) ≤ Real.log (m : ℝ) + 1 / (R : ℝ) := by
  have h := harmonicPart_bounds hR (m * R - R)
  have hend : R + (m * R - R) = m * R := by
    rw [Nat.add_comm, Nat.sub_add_cancel (Nat.le_mul_of_pos_left R hm)]
  rw [hend, Nat.cast_mul, Real.log_mul (by positivity : (m : ℝ) ≠ 0)
    (by positivity : (R : ℝ) ≠ 0), add_sub_cancel_right] at h
  exact ⟨h.1, h.2.trans (sub_le_self _ (by positivity))⟩

theorem ratLog_error {R m : ℕ} (hR : 0 < R) (hm : 0 < m) :
    |(ratLog R m : ℝ) - Real.log (m : ℝ)| ≤ 1 / (R : ℝ) := by
  obtain ⟨h₁, h₂⟩ := ratLog_bounds hR hm
  rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
  linarith only [h₂]

theorem ratLog_le {R m : ℕ} (hR : 0 < R) (hm : 0 < m) :
    (ratLog R m : ℝ) ≤ (m : ℝ) := by
  have h₁ : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R from hR)
  have h₂ : (1 : ℝ) / R ≤ 1 := (div_le_iff₀ (by positivity : 0 < (R : ℝ))).mpr
    (by simpa only [one_mul] using h₁)
  have h₃ := Real.log_le_sub_one_of_pos (by positivity : 0 < (m : ℝ))
  linarith only [(ratLog_bounds hR hm).2, h₂, h₃]

theorem prod_error {B δ : ℝ} (hB : 1 ≤ B) (hδ : 0 ≤ δ)
    (f g : ℕ → ℝ) (s : Finset ℕ)
    (h : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ f i ∧ f i ≤ B ∧ f i - g i ≤ δ) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ (s.card : ℝ) * B ^ s.card * δ := by
  have hmono : (∏ i ∈ s, g i) ≤ ∏ i ∈ s, f i :=
    Finset.prod_le_prod (fun i hi => (h i hi).1) (fun i hi => (h i hi).2.1)
  rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
  clear hmono
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have hs : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ f i ∧ f i ≤ B ∧ f i - g i ≤ δ :=
        fun i hi => h i (Finset.mem_insert_of_mem hi)
      obtain ⟨_, _, hfa, hda⟩ := h a (Finset.mem_insert_self _ _)
      have hb : 0 ≤ B := zero_le_one.trans hB
      have hgp : 0 ≤ ∏ i ∈ s, g i := Finset.prod_nonneg (fun i hi => (hs i hi).1)
      have hgf : (∏ i ∈ s, g i) ≤ ∏ i ∈ s, f i :=
        Finset.prod_le_prod (fun i hi => (hs i hi).1) (fun i hi => (hs i hi).2.1)
      have hgb : (∏ i ∈ s, g i) ≤ B ^ s.card := by
        calc
          _ ≤ ∏ _i ∈ s, B := Finset.prod_le_prod (fun i hi => (hs i hi).1)
            (fun i hi => (hs i hi).2.1.trans (hs i hi).2.2.1)
          _ = _ := by rw [Finset.prod_const]
      rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
        Nat.cast_add, Nat.cast_one, pow_succ]
      calc
        _ = f a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) +
            (f a - g a) * (∏ i ∈ s, g i) := by ring
        _ ≤ B * ((s.card : ℝ) * B ^ s.card * δ) + δ * B ^ s.card :=
          add_le_add (mul_le_mul hfa (ih hs) (sub_nonneg.mpr hgf) hb)
            (mul_le_mul hda hgb hgp hδ)
        _ ≤ B * ((s.card : ℝ) * B ^ s.card * δ) + δ * (B ^ s.card * B) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_right (pow_nonneg hb _) hB) hδ)
        _ = _ := by ring

/-- Uniform rational replacement on the entire shift box, including empty products. -/
theorem ratWeight_error {R k x n : ℕ} (hR : 0 < R) (hx : 1 ≤ x) (hn : n ∈ Finset.Icc 1 x)
    {s : Finset ℕ} (hs : s ∈ box k x) :
    |(ratWeight R s x n : ℝ) - ChanEndpoints.weight s x n| ≤
      (k : ℝ) * (2 * (x : ℝ)) ^ k / (R : ℝ) := by
  unfold box at hs
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  by_cases hcut : ChanEndpoints.cut x < n
  · rw [ratWeight, if_pos hcut, ChanEndpoints.weight, if_pos hcut]
    have hcast : ((∏ i ∈ s, ratLog R (n + 1 + i) : ℚ) : ℝ) =
        ∏ i ∈ s, (ratLog R (n + 1 + i) : ℝ) :=
      map_prod (Rat.castHom ℝ) (fun i => ratLog R (n + 1 + i)) s
    rw [hcast]
    let f (i : ℕ) := (ratLog R (n + 1 + i) : ℝ)
    let g (i : ℕ) := Real.log ((n + 1 + i : ℕ) : ℝ)
    have hB : 1 ≤ 2 * (x : ℝ) := by exact_mod_cast (show 1 ≤ 2 * x by omega)
    have hh : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ f i ∧ f i ≤ 2 * (x : ℝ) ∧
        f i - g i ≤ 1 / (R : ℝ) := by
      intro i hi
      have hn' := (Finset.mem_Icc.mp hn).2
      have hi' := Finset.mem_range.mp (hsub hi)
      have hm : 0 < n + 1 + i := by omega
      have hmx : ((n + 1 + i : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
        exact_mod_cast (show n + 1 + i ≤ 2 * x by omega)
      unfold f g
      exact ⟨Real.log_nonneg (by exact_mod_cast (show 1 ≤ n + 1 + i from hm)),
        (ratLog_bounds hR hm).1, (ratLog_le hR hm).trans hmx,
        (le_abs_self _).trans (ratLog_error hR hm)⟩
    have hu := prod_error hB (by positivity : (0 : ℝ) ≤ 1 / R) f g s hh
    rw [hcard] at hu
    exact hu.trans_eq (by rw [← mul_div_assoc, mul_one])
  · rw [ratWeight, if_neg hcut, ChanEndpoints.weight, if_neg hcut, Rat.cast_zero, sub_zero, abs_zero]
    positivity

end MasterPackage.HardyLittlewood.Composite194
