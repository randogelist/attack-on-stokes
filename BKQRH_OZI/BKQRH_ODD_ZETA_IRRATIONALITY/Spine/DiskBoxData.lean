import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskBoxOps
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskQuartic
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskSamples

/-!
Rational enclosures of the comparison data used by the finite disk tests.
Indices 0 through 12 are the requested Taylor orders. Both comparison
quartics have zero coefficients from index 5 onward.
-/

noncomputable section
namespace BKQ

private theorem boxRat_value {a b d : ℤ} {z : ℂ} (hd : 0 < d)
    (he : z = ((a : ℂ) + (b : ℂ) * Complex.I) / (d : ℂ)) :
    (DBox.rat a b d).Covers z := by
  rw [he]
  exact DBox.rat_covers a b d hd

private theorem boxRat_pair {a b d : ℤ} {z : ℂ} (hd : 0 < d)
    (he : z = (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) / (d : ℂ)) :
    (DBox.rat a b d).Covers z := by
  apply boxRat_value hd
  rw [he]
  have h : (⟨(a : ℝ), (b : ℝ)⟩ : ℂ) = (a : ℂ) + (b : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [h]

private theorem boxRat_inv {a b d : ℤ} {z : ℂ} (hd : 0 < d)
    (he : ((a : ℂ) + (b : ℂ) * Complex.I) / (d : ℂ) * z = 1) :
    (DBox.rat a b d).Covers z⁻¹ := by
  have hz : z ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact zero_ne_one he
  apply boxRat_value hd
  rw [← one_div, div_eq_iff hz]
  exact he.symm

def boxA : DBox := DBox.rat 67 1415 100
def boxB : DBox := DBox.rat (-33) 1415 100

/-- The denominators of the two reciprocals are 33² + 1415² and 133² + 1415². -/
def boxInvA : DBox := DBox.rat (-3300) (-141500) 2003314
def boxInvB : DBox := DBox.rat (-13300) (-141500) 2019914

theorem boxA_covers : boxA.Covers center := by
  unfold boxA
  apply boxRat_value
  · norm_num
  · unfold center
    push_cast
    ring

theorem boxB_covers : boxB.Covers (center - 1) := by
  unfold boxB
  apply boxRat_value
  · norm_num
  · unfold center
    push_cast
    ring

theorem boxInvA_covers : boxInvA.Covers ((center - 1)⁻¹) := by
  unfold boxInvA
  apply boxRat_inv
  · norm_num
  · push_cast
    apply Complex.ext <;>
      norm_num [center, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]

theorem boxInvB_covers : boxInvB.Covers ((center - 1 - 1)⁻¹) := by
  unfold boxInvB
  apply boxRat_inv
  · norm_num
  · push_cast
    apply Complex.ext <;>
      norm_num [center, Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im]

def boxSampleA : ℕ → DBox
  | 0 => DBox.rat (-14) (-316) 1000000000
  | 1 => DBox.rat (-327) 18 1000000000
  | 2 => DBox.rat (-157) 83 1000000000
  | 3 => DBox.rat 18 (-361) 1000000000
  | 4 => DBox.rat (-170) 335 1000000000
  | 5 => DBox.rat 1594764 3183512 1000000000
  | 6 => DBox.rat (-87316) (-587669) 1000000000
  | 7 => DBox.rat (-16409) 87081 1000000000
  | 8 => DBox.rat 6107 (-10339) 1000000000
  | 9 => DBox.rat (-1165) 938 1000000000
  | 10 => DBox.rat 164 (-53) 1000000000
  | 11 => DBox.rat (-19) (-2) 1000000000
  | 12 => DBox.rat 1 0 1000000000
  | _ => DBox.zero

set_option maxHeartbeats 1200000 in
theorem boxSampleA_covers (n : ℕ) (hn : n < 13) :
    (boxSampleA n).Covers (sampleA n) := by
  interval_cases n <;> simp only [boxSampleA, sampleA] <;>
    apply boxRat_pair <;> norm_num

def boxSampleJ : ℕ → DBox
  | 0 => DBox.rat 232 (-170) 1000000000
  | 1 => DBox.rat 315 (-215) 1000000000
  | 2 => DBox.rat 368 288 1000000000
  | 3 => DBox.rat (-220) 268 1000000000
  | 4 => DBox.rat 290 (-401) 1000000000
  | 5 => DBox.rat 361111 (-6063865) 1000000000
  | 6 => DBox.rat (-428723) 987402 1000000000
  | 7 => DBox.rat 118296 (-121501) 1000000000
  | 8 => DBox.rat (-21994) 9989 1000000000
  | 9 => DBox.rat 3147 (-144) 1000000000
  | 10 => DBox.rat (-359) (-128) 1000000000
  | 11 => DBox.rat 31 28 1000000000
  | 12 => DBox.rat (-2) (-5) 1000000000
  | _ => DBox.zero

set_option maxHeartbeats 1200000 in
theorem boxSampleJ_covers (n : ℕ) (hn : n < 13) :
    (boxSampleJ n).Covers (sampleJ n) := by
  interval_cases n <;> simp only [boxSampleJ, sampleJ] <;>
    apply boxRat_pair <;> norm_num

def boxACoeff : ℕ → DBox
  | 0 => DBox.rat 123345 28618 1000000
  | 1 => DBox.rat 688090 81694 1000000
  | 2 => DBox.rat (-271510) (-87139) 1000000
  | 3 => DBox.rat 70233 42412 1000000
  | 4 => DBox.rat (-12835) (-13508) 1000000
  | _ => DBox.zero

set_option maxHeartbeats 1200000 in
theorem boxACoeff_covers (n : ℕ) (hn : n < 13) :
    (boxACoeff n).Covers (emACoeff n) := by
  interval_cases n <;> norm_num [boxACoeff, emACoeff, emQuartic] <;>
    first | exact DBox.zero_covers | (apply boxRat_pair <;> norm_num)

def boxJCoeff : ℕ → DBox
  | 0 => DBox.rat 1044326 228622 1000000
  | 1 => DBox.rat (-813382) (-375688) 1000000
  | 2 => DBox.rat 304401 251085 1000000
  | 3 => DBox.rat (-67997) (-101331) 1000000
  | 4 => DBox.rat 8093 28633 1000000
  | _ => DBox.zero

set_option maxHeartbeats 1200000 in
theorem boxJCoeff_covers (n : ℕ) (hn : n < 13) :
    (boxJCoeff n).Covers (emJCoeff n) := by
  interval_cases n <;> norm_num [boxJCoeff, emJCoeff, emQuartic] <;>
    first | exact DBox.zero_covers | (apply boxRat_pair <;> norm_num)

end BKQ
end
