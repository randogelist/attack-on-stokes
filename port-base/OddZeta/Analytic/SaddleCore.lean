import OddZeta.Analytic.Saddle
import OddZeta.Analytic.SaddleAux

/-!
# Shared saddle-phase and normalization identities

These path-independent declarations are moved verbatim from SaddleAux2,
SaddleAux3 and SaddleAux4. The specialized four-piece path proof continues
to import these declarations through SaddleAux2, while the general
Saddle2 construction no longer imports that specialized proof.
-/

namespace OddZeta

open Complex MeasureTheory Filter Topology

/-- The algebra behind the identification of the dominant mode on `σ`. -/
theorem key_identity {Q v T E G c sq e1 eh EH AA fe Gh ε : ℂ} (hc : c ≠ 0) (hAA : AA ≠ 0)
    (hEH : EH ≠ 0) (hfe : fe ≠ 0) (hGh : Gh ≠ 0) (hQ : Q = c * sq / (AA * EH))
    (hε : ε = G / (AA * fe * Gh) - 1) (hexp : E * fe = e1 * eh * EH) :
    Q * (v * (T * G)) =
      e1 * (sq * (eh * (v * Gh) * (1 + ε))) + Q * v * ((T - c⁻¹ * E) * G) := by
  subst hQ hε
  field_simp
  linear_combination (sq * v * G) * hexp

namespace Params

variable {P : Params} {D : PathData} {b c c₀ ε₀ : ℝ}

/-! ### The phase `Fd` -/

theorem hasDerivAt_Fd {z : ℂ} (hz : P.Good z) :
    HasDerivAt P.Fd (P.f' z + I * ((P.r : ℂ) - 2) * Real.pi) z := by
  have := (hasDerivAt_f hz).add ((hasDerivAt_id' z).const_mul (I * ((P.r : ℂ) - 2) * Real.pi))
  convert this using 1
  · rfl
  · ring

theorem re_Fd (u : ℂ) : (P.Fd u).re = (P.f u).re - (P.r - 2) * Real.pi * u.im := by
  unfold Fd
  rw [add_re, re_I_mul_sub_two]
  ring

theorem im_Fd' (w : ℂ) : (w + I * ((P.r : ℂ) - 2) * Real.pi).im = w.im + (P.r - 2) * Real.pi := by
  simp only [add_im, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, sub_re, sub_im,
    natCast_re, natCast_im, re_ofNat, im_ofNat]
  ring

theorem re_Fd' (w : ℂ) : (w + I * ((P.r : ℂ) - 2) * Real.pi).re = w.re := by
  simp only [add_re, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, sub_re, sub_im,
    natCast_re, natCast_im, re_ofNat, im_ofNat]
  ring

/-- The normalisation `(r-1)! √n / (Aₙ e^{nH})`. -/
noncomputable def Qn (P : Params) (H : ℝ) (n : ℕ) : ℝ :=
  ((P.r - 1).factorial : ℝ) * Real.sqrt n / (P.An n * Real.exp (n * H))

theorem Qn_nonneg (hP : P.Valid) (H : ℝ) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ P.Qn H n := by
  have := An_pos hP hn
  unfold Qn
  positivity

/-- `Qₙ · Aₙ e^{n(H - κ)} = (r-1)! √n e^{-κn}`. -/
theorem Qn_mul (hP : P.Valid) (H κ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    P.Qn H n * (P.An n * Real.exp (n * (H - κ))) =
      ((P.r - 1).factorial : ℝ) * Real.sqrt n * Real.exp (-κ * n) := by
  have hA := An_pos hP hn
  have he : Real.exp (n * (H - κ)) = Real.exp (n * H) * Real.exp (-κ * n) := by
    rw [← Real.exp_add]; ring_nf
  unfold Qn
  rw [he]
  field_simp

theorem im_natCast_mul (n : ℕ) (u : ℂ) : ((n : ℂ) * u).im = n * u.im := by
  simp

/-- The dominant bound for the integrand on `L`. -/
theorem norm_integrand_le (hP : P.Valid) {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu : u.im ≤ 0) {C : ℝ}
    (hGh : P.Ghat u ≠ 0)
    (hE : ‖P.G n (n * u) / (P.An n * exp (n * P.f u) * P.Ghat u) - 1‖ ≤ C / n) :
    ‖trigS P.r (n * u) * P.G n (n * u)‖ ≤
      2 * (1 + |C|) * P.An n * Real.exp (n * (P.Fd u).re) * ‖P.Ghat u‖ := by
  have hA := An_pos hP hn
  have hr : 2 ≤ P.r := by have := hP.three_le_r; omega
  have him : ((n : ℂ) * u).im ≤ 0 := by
    rw [im_natCast_mul]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hu
  have h1 := norm_trigS_le hr him
  have h2 := norm_G_le hn hA hGh hE
  have hexp : Real.exp ((P.r - 2) * Real.pi * (-((n : ℂ) * u).im)) *
      Real.exp (n * (P.f u).re) = Real.exp (n * (P.Fd u).re) := by
    rw [← Real.exp_add, re_Fd, im_natCast_mul]; ring_nf
  calc ‖trigS P.r (n * u) * P.G n (n * u)‖
      = ‖trigS P.r (n * u)‖ * ‖P.G n (n * u)‖ := norm_mul _ _
    _ ≤ (2 * Real.exp ((P.r - 2) * Real.pi * (-((n : ℂ) * u).im))) *
        ((1 + |C|) * (P.An n * Real.exp (n * (P.f u).re) * ‖P.Ghat u‖)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = 2 * (1 + |C|) * P.An n * (Real.exp ((P.r - 2) * Real.pi * (-((n : ℂ) * u).im)) *
        Real.exp (n * (P.f u).re)) * ‖P.Ghat u‖ := by ring
    _ = _ := by rw [hexp]

/-- The bound for the subdominant modes. -/
theorem norm_sub_integrand_le (hP : P.Valid) {n : ℕ} (hn : 1 ≤ n) {u : ℂ} (hu : u.im ≤ 0)
    {C : ℝ} (hGh : P.Ghat u ≠ 0)
    (hE : ‖P.G n (n * u) / (P.An n * exp (n * P.f u) * P.Ghat u) - 1‖ ≤ C / n) :
    ‖(trigS P.r (n * u) - ((P.r - 1).factorial : ℂ)⁻¹ *
        exp (I * Real.pi * ((P.r : ℂ) - 2) * (n * u))) * P.G n (n * u)‖ ≤
      (1 + |C|) * P.An n * Real.exp (n * ((P.Fd u).re + 2 * Real.pi * u.im)) *
        ‖P.Ghat u‖ := by
  have hA := An_pos hP hn
  have hr : 2 ≤ P.r := by have := hP.three_le_r; omega
  have him : ((n : ℂ) * u).im ≤ 0 := by
    rw [im_natCast_mul]; exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hu
  have h1 := norm_trigS_sub_le hr him
  have h2 := norm_G_le hn hA hGh hE
  have hexp : Real.exp ((P.r - 4) * Real.pi * (-((n : ℂ) * u).im)) *
      Real.exp (n * (P.f u).re) = Real.exp (n * ((P.Fd u).re + 2 * Real.pi * u.im)) := by
    rw [← Real.exp_add, re_Fd, im_natCast_mul]; ring_nf
  calc _ = ‖trigS P.r (n * u) - ((P.r - 1).factorial : ℂ)⁻¹ *
        exp (I * Real.pi * ((P.r : ℂ) - 2) * (n * u))‖ * ‖P.G n (n * u)‖ := norm_mul _ _
    _ ≤ Real.exp ((P.r - 4) * Real.pi * (-((n : ℂ) * u).im)) *
        ((1 + |C|) * (P.An n * Real.exp (n * (P.f u).re) * ‖P.Ghat u‖)) :=
        mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    _ = (1 + |C|) * P.An n * (Real.exp ((P.r - 4) * Real.pi * (-((n : ℂ) * u).im)) *
        Real.exp (n * (P.f u).re)) * ‖P.Ghat u‖ := by ring
    _ = _ := by rw [hexp]

theorem norm_cexp_I_mul (n : ℕ) (α : ℝ) : ‖cexp (I * (n * α))‖ = 1 := by
  rw [show I * ((n : ℂ) * α) = ((n * α : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

end Params

end OddZeta
