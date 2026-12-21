import RHRed.Box
import RHInterchange

/-! Arithmetic input for one cutoff. Use a single positive tolerance
    ε(X) for the whole finite box and keep the factor two of slack. -/

namespace RHRed.Box
open DirichletCharacter RHInterchange

/-- At scale X we only require X^Re(z) ≤ 2√X. The one-sided arithmetic
estimate is used at ε = 1/(128(1+log X)), independently of the zero.
The choice of auxiliary prime inside the twist lemma may depend on z. -/
theorem cap {T X : ℝ} (hX : 4 ≤ X) {z : ℂ} (hz : z ∈ zeros T) :
    X ^ z.re ≤ 2 * Real.sqrt X := by
  obtain ⟨_, h1, _, hzero⟩ := hz
  have hzeta : riemannZeta z = 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzero
  have hne : z ≠ 1 := by
    intro he
    rw [he, Complex.one_re] at h1
    exact (lt_irrefl _ h1)
  have hprincipal : entireL (1 : DirichletCharacter ℂ 18480) = LFunctionTrivChar₁ 18480 := by
    simp [entireL]
  have hinduced : entireL (1 : DirichletCharacter ℂ 18480) z = 0 := by
    rw [hprincipal, LFunctionTrivChar₁, Function.update_of_ne hne]
    simp only [LFunctionTrivChar_eq_mul_riemannZeta (N := 18480) hne, hzeta, mul_zero]
  have hu : IsUnit (9239 : ZMod 18480) :=
    .of_mul_eq_one (9239 : ZMod 18480) (by
      change (9239 * 9239 : Fin 18480) = 1
      exact Fin.ext rfl)
  have hx : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hl := Real.log_nonneg hx
  let ε : ℝ := 1 / (128 * (1 + Real.log X))
  have hd : 0 < 128 * (1 + Real.log X) := by positivity
  have he : 0 < ε / 6 ∧ ε < 1 / 100 := by
    dsimp [ε]
    exact ⟨by positivity, (div_lt_iff₀ hd).mpr (by linarith)⟩
  have hb : 1 / 2 < 8 * ε + (2 : ℝ)⁻¹ := by linarith [he.1]
  have hzle : z.re ≤ 8 * ε + (2 : ℝ)⁻¹ := by
    apply le_of_not_gt
    intro hgap
    refine entireL_ne_zero_of_primeError_le hb hu (fun d hd' ↦ ?_) z hgap
      (1 : DirichletCharacter ℂ 18480) hinduced
    let P : Parameters := ⟨18480, d.1, dvd_refl _, d.2, auxPrimeCongruences d hd'⟩
    exact ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩, fixedBound d hd' ε he⟩
  have heq : ε * (128 * (1 + Real.log X)) = 1 := div_mul_cancel₀ _ hd.ne'
  rw [Real.sqrt_eq_rpow]
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos hx0 _) (by positivity)).mp
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hx0 _).ne',
    Real.log_rpow hx0, Real.log_rpow hx0]
  linarith only [mul_le_mul_of_nonneg_right hzle hl, heq, he.1, Real.log_two_gt_d9]

/-- A single choice of scale excludes any strip zero strictly to the right of one half.
This consequence of the finite box estimate is shared by the two native arguments. -/
theorem re_le_half_of_strip_zero {z : ℂ} (h0 : 0 < z.re) (h1 : z.re < 1)
    (hzeta : riemannZeta z = 0) : z.re ≤ 1 / 2 := by
  apply le_of_not_gt
  intro hhalf
  have hz : z ∈ zeros (|z.im| + 1) := by
    refine ⟨h0, h1, by linarith, ?_⟩
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hzeta
  let δ : ℝ := z.re - 1 / 2
  have hd : 0 < δ := by dsimp [δ]; linarith
  let y : ℝ := 4 + 2 / δ
  have hy : 4 ≤ y := le_add_of_nonneg_right (by positivity)
  have he : 4 ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  have hc := cap he hz
  rw [Real.sqrt_eq_rpow] at hc
  have hp := Real.exp_pos y
  have hl := Real.log_le_log (Real.rpow_pos_of_pos hp _) hc
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.rpow_pos_of_pos hp _).ne',
    Real.log_rpow hp, Real.log_rpow hp, Real.log_exp] at hl
  have hprod : δ * y = 4 * δ + 2 := by
    dsimp [y]
    field_simp
    <;> ring
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  dsimp only [δ] at hprod hd
  linarith only [hprod, hd, hl, hlog]

end RHRed.Box
