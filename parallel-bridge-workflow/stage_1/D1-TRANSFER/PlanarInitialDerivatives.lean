import PlanarExpandingSquares

namespace D1Transfer.PlanarSquares
open ModifiedNSE MeasureTheory
open scoped ContDiff ENNReal

private abbrev X := Euclidean.Space 2
private noncomputable abbrev projection (i : Fin 2) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) i
private noncomputable abbrev axisMap (i : Fin 2) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (Euclidean.basis i)
private noncomputable abbrev phase (R : ℝ) (i : Fin 2) : X →L[ℝ] ℝ := R⁻¹ • projection i
private noncomputable abbrev chartBound := 1 + ‖axisMap 0‖ + ‖axisMap 1‖

private theorem phase_derivative {R : ℝ} (hR : 0 < R) (i : Fin 2) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (bound : ∀ y, |iteratedDeriv n f y| ≤ 1) (x : X) :
    ‖iteratedFDeriv ℝ n (f ∘ phase R i) x‖ ≤ R⁻¹ ^ n := by
  have hp : ‖projection i‖ ≤ 1 := (projection i).opNorm_le_bound zero_le_one
    fun y => by simpa using PiLp.norm_apply_le y i
  have hphase : ‖phase R i‖ ≤ R⁻¹ := by
    rw [phase, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact mul_le_of_le_one_right (inv_nonneg.mpr hR.le) hp
  rw [(phase R i).iteratedFDeriv_comp_right hf x (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))]
  apply ((iteratedFDeriv ℝ n f _).norm_compContinuousLinearMap_le _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (bound _)).trans
    (pow_le_pow_left₀ (norm_nonneg _) hphase _)

private noncomputable abbrev wave (R : ℝ) (i : Fin 2) : X → ℝ :=
  R • (Real.sin ∘ phase R i)

private theorem wave_smooth (R : ℝ) (i : Fin 2) : ContDiff ℝ ∞ (wave R i) :=
  contDiff_const.smul (Real.contDiff_sin.comp (phase R i).contDiff)

private theorem chart_sum {R : ℝ} (hR : 0 < R) :
    chart R⁻¹ = (axisMap 0 ∘ wave R 0) + (axisMap 1 ∘ wave R 1) := by
  funext x
  rw [chart_trig hR]
  ext i
  fin_cases i <;> simp [axisMap, wave, phase, projection, Euclidean.basis, PiLp.add_apply,
    PiLp.smul_apply, Function.comp_def, ContinuousLinearMap.smulRight_apply] <;> rfl

private theorem folded_chart_smooth {R : ℝ} (hR : 0 < R) : ContDiff ℝ ∞ (chart R⁻¹) := by
  rw [chart_sum hR]
  exact ((axisMap 0).contDiff.comp (wave_smooth _ _)).add
    ((axisMap 1).contDiff.comp (wave_smooth _ _))

private theorem chart_derivative {R : ℝ} (hR : 1 ≤ R) {n : ℕ} (hn : 1 ≤ n) (x : X) :
    ‖iteratedFDeriv ℝ n (chart R⁻¹) x‖ ≤ chartBound ^ n := by
  have pos : 0 < R := by linarith
  have hw (i : Fin 2) : ‖iteratedFDeriv ℝ n (wave R i) x‖ ≤ 1 := by
    rw [wave, iteratedFDeriv_const_smul_apply (Real.contDiff_sin.comp
      (phase R i).contDiff : ContDiff ℝ n _).contDiffAt, norm_smul, Real.norm_of_nonneg pos.le]
    have h := phase_derivative pos i Real.contDiff_sin n (Real.abs_iteratedDeriv_sin_le_one n) x
    apply (mul_le_mul_of_nonneg_left h pos.le).trans
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [pow_add, pow_one, ← mul_assoc, mul_inv_cancel₀ pos.ne', one_mul]
    exact pow_le_one₀ (inv_nonneg.mpr pos.le) (inv_le_one_of_one_le₀ hR)
  have hc (i : Fin 2) := (axisMap i).norm_iteratedFDeriv_comp_left
    (x := x) (wave_smooth R i).contDiffAt (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤) : (n : ℕ∞ω) ≤ (⊤ : ℕ∞))
  have hs (i : Fin 2) : ContDiff ℝ n (axisMap i ∘ wave R i) :=
    ((axisMap i).contDiff.comp (wave_smooth _ _)).of_le (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))
  rw [chart_sum pos, iteratedFDeriv_add_apply (hs 0).contDiffAt (hs 1).contDiffAt]
  apply (norm_add_le ..).trans
  apply (add_le_add ((hc 0).trans (mul_le_of_le_one_right (norm_nonneg _) (hw 0)))
    ((hc 1).trans (mul_le_of_le_one_right (norm_nonneg _) (hw 1)))).trans
  have h1 : 1 ≤ chartBound := by dsimp only [chartBound]; linarith [norm_nonneg (axisMap 0), norm_nonneg (axisMap 1)]
  exact (by dsimp only [chartBound]; linarith : ‖axisMap 0‖ + ‖axisMap 1‖ ≤ chartBound).trans
    (by simpa using pow_le_pow_right₀ h1 hn)

/-- For any order, each component of the folded physical initial velocity has a
uniform squared L² bound for its full Fréchet derivative on a period cell. -/
theorem square_initial_derivatives (a : Euclidean.Datum 2) (i : Fin 2) (n : ℕ) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ R, 1 ≤ R →
      (∫⁻ x in cell R, ENNReal.ofReal
        (‖iteratedFDeriv ℝ n (fun y => physicalDatum R a y i) x‖ ^ 2)) ≤ B := by
  let g := a.value.postcompCLM (projection i)
  let K := 2 ^ (2 : ℕ) * (Finset.Iic (2,n)).sup (fun p => SchwartzMap.seminorm ℝ p.1 p.2) g
  let C (m : ℕ) : ℝ := m.factorial * K * chartBound ^ m
  let B := ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * C (n-j)
  apply (show (∃ A : ℝ≥0∞, A < ⊤ ∧ ∀ R, 0 < R → 1 ≤ R →
      (∫⁻ x in cell R, ENNReal.ofReal (‖iteratedFDeriv ℝ n (fun y => physicalDatum R a y i) x‖^2)) ≤ A) → _
      from fun ⟨A,hA,h⟩ => ⟨A,hA,fun R hR => h R (by linarith) hR⟩)
  apply uniform_cell_integral (K := B)
  intro R pos hR x
  let z := chart R⁻¹ x
  let w := (1+‖z‖)^2
  have hw : 0 < w := by dsimp [w]; positivity
  have hg (j : ℕ) (hj : j ≤ n) : w * ‖iteratedFDeriv ℝ j g z‖ ≤ K :=
    SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (2,n)) le_rfl hj g z
  have hcomp (m : ℕ) (hm : m ≤ n) :
      w * ‖iteratedFDeriv ℝ m (g ∘ chart R⁻¹) x‖ ≤ C m := by
    have hc := norm_iteratedFDeriv_comp_le (g.smooth ⊤) (folded_chart_smooth pos)
      (n := m) (by exact_mod_cast (le_top : (m : ℕ∞) ≤ ⊤)) x (C := K / w) (D := chartBound)
      (fun j hj => (le_div_iff₀ hw).mpr (by simpa [mul_comm] using hg j (hj.trans hm)))
      (fun j hj _ => chart_derivative hR hj x)
    apply (mul_le_mul_of_nonneg_left hc hw.le).trans_eq
    dsimp only [C]
    field_simp
  let l : Fin 2 := if i = 0 then 1 else 0
  have he : (fun y => physicalDatum R a y i) =
      fun y => (Real.cos ∘ phase R l) y * (g ∘ chart R⁻¹) y := by
    funext y
    exact physicalDatum_component pos a i y
  rw [he]
  change w * _ ≤ _
  apply (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le
    (Real.contDiff_cos.comp (phase R l).contDiff)
    ((g.smooth ⊤).comp (folded_chart_smooth pos)) x (n := n) (by exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤))) hw.le).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have hcos := (phase_derivative pos l Real.contDiff_cos j
    (Real.abs_iteratedDeriv_cos_le_one j) x).trans
    (pow_le_one₀ (inv_nonneg.mpr pos.le) (inv_le_one_of_one_le₀ hR))
  calc
    _ = (n.choose j : ℝ) * (‖iteratedFDeriv ℝ j (Real.cos ∘ phase R l) x‖ *
      (w * ‖iteratedFDeriv ℝ (n-j) (g ∘ chart R⁻¹) x‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (mul_nonneg hw.le (norm_nonneg _)) hcos).trans
        (hcomp _ (Nat.sub_le ..))) (by positivity)

#print axioms square_initial_derivatives
end D1Transfer.PlanarSquares
