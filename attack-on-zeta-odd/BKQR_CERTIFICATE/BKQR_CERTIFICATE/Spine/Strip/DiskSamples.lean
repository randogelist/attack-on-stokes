import Mathlib.Tactic.IntervalCases
import BKQR_CERTIFICATE.Spine.Strip.DiskCertificate

/-!
Numerical targets in billionths for the Taylor coefficients of the
Euler–Maclaurin residuals. The table is rounded down componentwise.
Only its slack is proved by rational arithmetic here. Relating the
centers to the analytic Taylor coefficients is a separate obligation.
-/

noncomputable section
namespace BKQ.Certificate.Strip

def sampleA : ℕ → ℂ
  | 0 => (⟨-14, -316⟩ : ℂ) / 1000000000
  | 1 => (⟨-327, 18⟩ : ℂ) / 1000000000
  | 2 => (⟨-157, 83⟩ : ℂ) / 1000000000
  | 3 => (⟨18, -361⟩ : ℂ) / 1000000000
  | 4 => (⟨-170, 335⟩ : ℂ) / 1000000000
  | 5 => (⟨1594764, 3183512⟩ : ℂ) / 1000000000
  | 6 => (⟨-87316, -587669⟩ : ℂ) / 1000000000
  | 7 => (⟨-16409, 87081⟩ : ℂ) / 1000000000
  | 8 => (⟨6107, -10339⟩ : ℂ) / 1000000000
  | 9 => (⟨-1165, 938⟩ : ℂ) / 1000000000
  | 10 => (⟨164, -53⟩ : ℂ) / 1000000000
  | 11 => (⟨-19, -2⟩ : ℂ) / 1000000000
  | 12 => (⟨1, 0⟩ : ℂ) / 1000000000
  | _ => 0

def sampleJ : ℕ → ℂ
  | 0 => (⟨232, -170⟩ : ℂ) / 1000000000
  | 1 => (⟨315, -215⟩ : ℂ) / 1000000000
  | 2 => (⟨368, 288⟩ : ℂ) / 1000000000
  | 3 => (⟨-220, 268⟩ : ℂ) / 1000000000
  | 4 => (⟨290, -401⟩ : ℂ) / 1000000000
  | 5 => (⟨361111, -6063865⟩ : ℂ) / 1000000000
  | 6 => (⟨-428723, 987402⟩ : ℂ) / 1000000000
  | 7 => (⟨118296, -121501⟩ : ℂ) / 1000000000
  | 8 => (⟨-21994, 9989⟩ : ℂ) / 1000000000
  | 9 => (⟨3147, -144⟩ : ℂ) / 1000000000
  | 10 => (⟨-359, -128⟩ : ℂ) / 1000000000
  | 11 => (⟨31, 28⟩ : ℂ) / 1000000000
  | 12 => (⟨-2, -5⟩ : ℂ) / 1000000000
  | _ => 0

/-- A common absolute error of one millionth for each of the 26 values
suffices. The input is about the finite approximant only. -/
def DiskSampleAccuracy : Prop :=
  ∀ n : ℕ, n < 13 →
    ‖diskCoeff emErrorA n - sampleA n‖ ≤ 1 / 1000000 ∧
    ‖diskCoeff emErrorJ n - sampleJ n‖ ≤ 1 / 1000000

set_option maxHeartbeats 1200000 in
theorem diskSampleSlack (n : ℕ) (hn : n < 13) :
    ‖sampleA n‖ ≤ diskBudget n - 1 / 1000000 ∧
    ‖sampleJ n‖ ≤ diskBudget n - 1 / 1000000 := by
  interval_cases n <;> constructor <;>
    rw [Complex.norm_def, Real.sqrt_le_iff, Complex.normSq_apply] <;>
    norm_num [sampleA, sampleJ, diskBudget, Complex.div_ofNat_re, Complex.div_ofNat_im]

private theorem sample_transfer (x y : ℂ) (b : ℝ)
    (hd : ‖x - y‖ ≤ 1 / 1000000) (hy : ‖y‖ ≤ b - 1 / 1000000) : ‖x‖ ≤ b := by
  have he := norm_add_le (x - y) y
  rw [sub_add_cancel] at he
  linarith only [he, hd, hy]

theorem diskCoefficientTests_of_samples (h : DiskSampleAccuracy) : DiskCoefficientTests := by
  intro n hn
  obtain ⟨ha, hj⟩ := h n hn
  obtain ⟨sa, sj⟩ := diskSampleSlack n hn
  exact ⟨sample_transfer _ _ _ ha sa, sample_transfer _ _ _ hj sj⟩

theorem certificate_of_samples (hp : PrimeLimitEvaluation) (ha : AperyAtThree)
    (he : EM12Estimate) (hs : DiskSampleAccuracy) (cx : CX_BKQRH) :
    (Irrational (riemannZeta 5).re ∧ Irrational (riemannZeta 7).re) ∧ CofinalChecks :=
  certificate_of_estimates hp ha he (diskCoefficientTests_of_samples hs) cx

end BKQ.Certificate.Strip
end
