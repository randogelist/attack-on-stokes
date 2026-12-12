import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskConvolution
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskTerms

/-!
The numerical proposition contains only finite arithmetic. All inputs at
these two centers are Gaussian rationals, represented in ℂ. This reduction
does not by itself prove the finite inequalities.
-/

noncomputable section
namespace BKQ

def emRationalCoeff (a : ℂ) (n : ℕ) : ℂ :=
  emLinCoeff a (emApproxRaw a) n

def AlgebraicDiskTests : Prop :=
  ∀ n : ℕ, n < 13 →
    ‖emRationalCoeff center n - emACoeff n - sampleA n‖ ≤ 1 / 2000000 ∧
    ‖emRationalCoeff center n - emRationalCoeff (center - 1) n -
      emJCoeff n - sampleJ n‖ ≤ 1 / 2000000

theorem emRationalCoeff_error (a : ℂ) (ha : ‖a‖ ≤ 15) (hr : -1 ≤ a.re)
    (hd : 12 ≤ ‖a - 1‖) (n : ℕ) (hn : n < 13) :
    ‖emFiniteCoeff a n - emRationalCoeff a n‖ ≤ 1 / 10^8 := by
  exact emLinCoeff_error a ha hd (emRaw a) (emApproxRaw a) n hn
    (fun k hl hu i hi => emRaw_error a ha hr k hl hu i (hi.trans_lt hn))

private theorem emTransfer (x y c d : ℂ) (he : ‖x - y‖ ≤ 2 / 10^8)
    (hs : ‖y - c - d‖ ≤ 1 / 2000000) : ‖x - c - d‖ ≤ 1 / 1000000 := by
  rw [show x - c - d = (x - y) + (y - c - d) by abel]
  exact (norm_add_le _ _).trans ((add_le_add he hs).trans (by norm_num))

theorem finiteDiskTests_of_algebraic (h : AlgebraicDiskTests) : FiniteDiskTests := by
  intro n hn
  have ha : ‖center‖ ≤ 15 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [center, Complex.mul_re, Complex.mul_im]
  have hb : ‖center - 1‖ ≤ 15 := by
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply]
    norm_num [center, Complex.mul_re, Complex.mul_im]
  have hd : 12 ≤ ‖center - 1‖ := by
    refine le_trans ?_ (Complex.im_le_norm _)
    norm_num [center, Complex.mul_im]
  have hd' : 12 ≤ ‖center - 1 - 1‖ := by
    refine le_trans ?_ (Complex.im_le_norm _)
    norm_num [center, Complex.mul_im]
  have h1 := emRationalCoeff_error center ha (by norm_num [center, Complex.mul_re]) hd n hn
  have h2 := emRationalCoeff_error (center - 1) hb
    (by norm_num [center, Complex.mul_re]) hd' n hn
  obtain ⟨hs, ht⟩ := h n hn
  refine ⟨emTransfer _ _ _ _ (h1.trans (by norm_num)) hs, emTransfer _ _ _ _ ?_ ht⟩
  rw [show emFiniteCoeff center n - emFiniteCoeff (center - 1) n -
    (emRationalCoeff center n - emRationalCoeff (center - 1) n) =
    (emFiniteCoeff center n - emRationalCoeff center n) -
    (emFiniteCoeff (center - 1) n - emRationalCoeff (center - 1) n) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (by norm_num))

end BKQ
end
