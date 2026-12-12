import BKQR_CERTIFICATE.Spine.Strip.DiskEMBounds

/-!
The remaining estimates in this version of the disk argument are
the order-twelve Euler–Maclaurin error and two lists of thirteen
Taylor comparisons. All circle and tail budgets are derived here
or in the imported modules.
-/

noncomputable section
namespace BKQ.Certificate.Strip

/-- An order-twelve Euler–Maclaurin bound with the cutoff fixed at 16.
The constants use 2π ≥ 6, 16^(-Re w) ≤ 16 and Re w + 11 ≥ 10. -/
def EM12Estimate : Prop :=
  ∀ w : ℂ, -1 ≤ w.re → 12 ≤ ‖w - 1‖ →
    ‖riemannZeta w - diskEM w‖ ≤ 4 * ‖emRising w 12‖ * 256 / (96^12 * 10)

/-- These inequalities refer to the derivatives of the explicit approximant.
Rounding data alone does not establish them in Lean. -/
def DiskCoefficientTests : Prop :=
  ∀ n : ℕ, n < 13 → ‖diskCoeff emErrorA n‖ ≤ diskBudget n ∧
    ‖diskCoeff emErrorJ n‖ ≤ diskBudget n

private theorem disk_translate_pole (z : ℂ) (hz : ‖z‖ ≤ 3 / 2) (t : ℝ) :
    12 ≤ ‖center + z - (t : ℂ) - 1‖ := by
  refine le_trans ?_ (Complex.im_le_norm _)
  have hc : center.im = 1415 / 100 := by norm_num [center, Complex.mul_im]
  have hi := (abs_le.mp ((Complex.abs_im_le_norm z).trans hz)).1
  simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.one_im, hc]
  linarith

private theorem em_circle (z : ℂ) (hz : ‖z‖ ≤ 3 / 2)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖diskEM (center + z - (t : ℂ))‖ ≤ 4608 := by
  have hc : center.re = 67 / 100 := by norm_num [center, Complex.mul_re]
  have hu : ‖center‖ ≤ 15 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [center, Complex.mul_re, Complex.mul_im]
  refine diskEM_bound _ ?_ ?_ (disk_translate_pole z hz t)
  · rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, hc]
    linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1, ht.2]
  · refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_of_nonneg ht.1]
    linarith [norm_add_le center z, ht.2]

private theorem em_factor (z : ℂ) (hz : ‖z‖ ≤ 1 / 4)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (l : ℕ) (hl : l < 12) :
    ‖center + z - (t : ℂ) + (l : ℂ)‖ ≤ 20 := by
  have hc : center.re = 67 / 100 := by norm_num [center, Complex.mul_re]
  have hi : center.im = 1415 / 100 := by norm_num [center, Complex.mul_im]
  have hr := abs_le.mp ((Complex.abs_re_le_norm z).trans hz)
  have hm := abs_le.mp ((Complex.abs_im_le_norm z).trans hz)
  have hl' : (l : ℝ) ≤ 11 := by exact_mod_cast (show l ≤ 11 by omega)
  have h1 : |67 / 100 + z.re - t + l| ≤ 12 := by
    rw [abs_le]
    constructor <;> linarith [ht.1, ht.2, Nat.cast_nonneg (α := ℝ) l, hr.1, hr.2]
  have h2 : |1415 / 100 + z.im| ≤ 15 := by
    rw [abs_le]
    constructor <;> linarith [hm.1, hm.2]
  rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.natCast_re, hc,
    Complex.add_im, Complex.sub_im, Complex.ofReal_im, Complex.natCast_im, hi,
    sub_zero, add_zero]
  refine ⟨by norm_num, ?_⟩
  have h1' := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (abs_nonneg _) h2 2
  rw [sq_abs] at h1' h2'
  nlinarith only [h1', h2']

private theorem em_error (he : EM12Estimate) (z : ℂ) (hz : ‖z‖ ≤ 1 / 4)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖riemannZeta (center + z - (t : ℂ)) - diskEM (center + z - (t : ℂ))‖ ≤
      1 / 1000000 := by
  have hr : -1 ≤ (center + z - (t : ℂ)).re := by
    have hc : center.re = 67 / 100 := by norm_num [center, Complex.mul_re]
    rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, hc]
    linarith [(abs_le.mp ((Complex.abs_re_le_norm z).trans hz)).1, ht.2]
  have hp : ‖emRising (center + z - (t : ℂ)) 12‖ ≤ (20 : ℝ)^12 := by
    rw [emRising, Complex.norm_prod]
    calc
      _ ≤ ∏ _l ∈ Finset.range 12, (20 : ℝ) :=
        Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun l hl => em_factor z hz t ht l (Finset.mem_range.mp hl))
      _ = _ := by simp
  refine (he _ hr (disk_translate_pole z (by linarith) t)).trans ?_
  have hb := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 4))
    (by norm_num : (0 : ℝ) ≤ 256)
  exact (div_le_div_of_nonneg_right hb
    (by norm_num : (0 : ℝ) ≤ 96^12 * 10)).trans (by norm_num)

theorem diskEMData_of_tests (he : EM12Estimate) (hc : DiskCoefficientTests) :
    DiskEMData := by
  have hb (z : ℂ) (hz : ‖z‖ ≤ 3 / 2) : ‖diskEM (center + z)‖ ≤ 4608 := by
    simpa using em_circle z hz 0 (by simp)
  have hb' (z : ℂ) (hz : ‖z‖ ≤ 3 / 2) : ‖diskEM (center + z - 1)‖ ≤ 4608 := by
    simpa using em_circle z hz 1 (by simp)
  refine ⟨?_, ⟨?_, fun n hn => (hc n hn).1⟩, ⟨?_, fun n hn => (hc n hn).2⟩⟩
  · intro z hz
    constructor
    · simpa using em_error he z hz 0 (by simp)
    · simpa using em_error he z hz 1 (by simp)
  · intro z hz
    have hz' : ‖z‖ ≤ 3 / 2 := by
      simpa only [dist_zero_right] using (Metric.mem_sphere.mp hz).le
    unfold emErrorA
    exact (norm_sub_le _ _).trans ((add_le_add (hb z hz') (diskA_large z hz')).trans
      (by norm_num))
  · intro z hz
    have hz' : ‖z‖ ≤ 3 / 2 := by
      simpa only [dist_zero_right] using (Metric.mem_sphere.mp hz).le
    unfold emErrorJ
    exact (norm_sub_le _ _).trans
      ((add_le_add ((norm_sub_le _ _).trans (add_le_add (hb z hz') (hb' z hz')))
        (diskJ_large z hz')).trans (by norm_num))

theorem zetaEnclosures_of_tests (he : EM12Estimate) (hc : DiskCoefficientTests) :
    ZetaEnclosures :=
  zetaEnclosures_of_em (diskEMData_of_tests he hc)

end BKQ.Certificate.Strip
end

namespace BKQ.Certificate.Strip

/-- Sufficient inputs with an explicit finite family of derivative bounds. -/
theorem certificate_of_estimates (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (he : EM12Estimate) (ht : DiskCoefficientTests) (cx : CX_BKQRH) :
    (Irrational (riemannZeta 5).re ∧ Irrational (riemannZeta 7).re) ∧ CofinalChecks :=
  certificate_of_enclosures hp ha (zetaEnclosures_of_tests he ht) cx

end BKQ.Certificate.Strip
