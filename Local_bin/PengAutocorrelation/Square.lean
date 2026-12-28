import Application
/-!
One real inequality suffices to check a compact cell. In particular no
derivative of a square root at an unknown positive argument is required.
-/
noncomputable section
namespace Peng.Cert
open Real OMA.S_arxiv_2606_27606

def forward (r : ℝ) := interp r * (m (r+1) - interp (r+1))
def reverseTerm (r : ℝ) := m (1/r) * (m (1+1/r) - interp (1+1/r)) / r^3
def need (r : ℝ) := demand r - W r / scale r
def gap (r : ℝ) := (need r)^2 - forward r - reverseTerm r
def test (r : ℝ) := 4*forward r*reverseTerm r - (max 0 (gap r))^2

lemma sqrt_test {a b d : ℝ}
    (ht : 0 < 4*a*b - (max 0 (d^2-a-b))^2) :
    0 < a ∧ 0 < b ∧ d ≤ Real.sqrt a + Real.sqrt b := by
  have hp : 0 < a*b := by linarith only [ht,sq_nonneg (max 0 (d^2-a-b))]
  rcases (mul_pos_iff.mp hp) with ⟨ha,hb⟩|⟨ha,hb⟩
  · have hh : max 0 (d^2-a-b) ≤ 2*Real.sqrt a*Real.sqrt b := by
      apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
      rw [mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
      linarith only [ht]
    refine ⟨ha,hb,?_⟩
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    rw [add_sq,Real.sq_sqrt ha.le,Real.sq_sqrt hb.le]
    linarith only [(le_max_right 0 (d^2-a-b)).trans hh]
  · have hx : 0 ≤ -a-b := by linarith
    have hu : -a-b ≤ max 0 (d^2-a-b) :=
      le_trans (by linarith only [sq_nonneg d]) (le_max_right _ _)
    linarith only [pow_le_pow_left₀ hx hu 2, sq_nonneg (a-b),ht]

def ScalarTest : Prop := ∀ r : ℝ, 1 ≤ r → r ≤ 640 → 0 < test r

lemma ScalarTest.signs (ok : ScalarTest) {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 640) :
    0 < forward r ∧ 0 < reverseTerm r ∧
    need r ≤ Real.sqrt (forward r) + Real.sqrt (reverseTerm r) :=
  sqrt_test (ok r hr hu)

lemma ScalarTest.next (ok : ScalarTest) {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 640) :
    interp (r+1) ≤ m (r+1) := by
  have hh := (ok.signs hr hu).1
  unfold forward at hh
  exact le_of_not_gt fun h => (not_lt_of_ge
    (mul_nonpos_of_nonneg_of_nonpos (interp_nn _) (sub_nonpos.mpr h.le))) hh

lemma ScalarTest.recip (ok : ScalarTest) {r : ℝ} (hr : 1 ≤ r) (hu : r ≤ 640)
    (hrec : 0 ≤ m (1/r)) : interp (1+1/r) ≤ m (1+1/r) := by
  have hh := (ok.signs hr hu).2.1
  unfold reverseTerm at hh
  have hp : 0 ≤ r := by linarith
  exact le_of_not_gt fun h => (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos hrec (sub_nonpos.mpr h.le)) (pow_nonneg hp _))) hh

theorem ScalarTest.compact (ok : ScalarTest)
    (low : ∀ r : ℝ, 1 ≤ r → r ≤ 1+1/640 → interp r ≤ m r)
    (recip_nn : ∀ r : ℝ, 1 ≤ r → 0 ≤ m (1/r)) :
    CompactMargins := by
  intro r hr hu
  have hp : 0 < r := by linarith
  refine ⟨?_,ok.next hr hu,recip_nn r hr,ok.recip hr hu (recip_nn r hr),?_⟩
  · rcases le_total r (1+1/640) with hl|hl
    · exact low r hr hl
    rcases le_total r 2 with hm|hm
    · have hq : 0 < r-1 := by linarith
      have h1 : 1 ≤ 1/(r-1) := (one_le_div hq).mpr (by linarith)
      have h2 : 1/(r-1) ≤ 640 := (div_le_iff₀ hq).mpr (by linarith)
      have h := ok.recip h1 h2 (recip_nn _ h1)
      rwa [show 1+1/(1/(r-1)) = r by rw [one_div,one_div,inv_inv];ring] at h
    · have h := ok.next (by linarith : 1 ≤ r-1) (by linarith)
      rwa [sub_add_cancel] at h
  · have hs := (ok.signs hr hu).2.2
    have he : Real.sqrt (reverseTerm r) =
        Real.sqrt (m (1/r)*(m (1+1/r)-interp (1+1/r))) / (r * Real.sqrt r) := by
      unfold reverseTerm
      rw [Real.sqrt_div (mul_nonneg (recip_nn _ hr)
        (sub_nonneg.mpr (ok.recip hr hu (recip_nn _ hr)))),
        show r^3 = r^2*r by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
    rw [he,need,forward] at hs
    exact sub_le_iff_le_add.mp hs

end Peng.Cert
