import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.DiskTaylor

/-!
The approximant is the finite sum through 15, with the six corrections
at 16 from Appendix A. All approximation hypotheses are on this explicit
function. The Taylor bound and the transfer to both zeta enclosures are
proved separately from the input estimates.
-/

noncomputable section
namespace BKQ

def emPower (n : ℕ) (w : ℂ) : ℂ :=
  Complex.exp (-w * (Real.log n : ℂ))

def emRising (w : ℂ) (r : ℕ) : ℂ :=
  ∏ l ∈ Finset.range r, (w + (l : ℂ))

/-- Values of B₂ through B₁₂ at the even indices used in the formula. -/
def emEven : ℕ → ℚ
  | 1 => 1 / 6
  | 2 => -1 / 30
  | 3 => 1 / 42
  | 4 => -1 / 30
  | 5 => 5 / 66
  | 6 => -691 / 2730
  | _ => 0

def emCorrection (w : ℂ) (j : ℕ) : ℂ :=
  (emEven j : ℂ) * emRising w (2*j-1) /
    (((2*j).factorial : ℂ) * 16 ^ (2*j-1))

def diskEM (w : ℂ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 16, emPower n w) +
    emPower 16 w * (1 / 2 + 16 / (w-1) + ∑ j ∈ Finset.Icc 1 6, emCorrection w j)

def emErrorA (z : ℂ) := diskEM (center + z) - diskA z

def emErrorJ (z : ℂ) := diskEM (center + z) - diskEM (center + z - 1) - diskJ z

/-- Two instances of the order-twelve analytic remainder. -/
def DiskEMRemainder : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ 1 / 4 →
    ‖riemannZeta (center + z) - diskEM (center + z)‖ ≤ 1 / 1000000 ∧
    ‖riemannZeta (center + z - 1) - diskEM (center + z - 1)‖ ≤ 1 / 1000000

/-- The outstanding analytic and coefficient estimates of Appendix A. -/
structure DiskEMData : Prop where
  remainder : DiskEMRemainder
  first : DiskTaylorData emErrorA
  second : DiskTaylorData emErrorJ

private theorem diskEM_diff (w : ℂ) (hw : w - 1 ≠ 0) : DifferentiableAt ℂ diskEM w := by
  have hdiv : DifferentiableAt ℂ (fun u : ℂ => 16 / (u - 1)) w :=
    by fun_prop (disch := assumption)
  unfold diskEM emPower emCorrection emRising
  fun_prop (disch := assumption)

private theorem diskEM_both (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) (3 / 2)) :
    DifferentiableAt ℂ (fun w : ℂ => diskEM (center + w)) z ∧
    DifferentiableAt ℂ (fun w : ℂ => diskEM (center + w - 1)) z := by
  rw [Metric.mem_closedBall, dist_zero_right] at hz
  have him := (Complex.abs_im_le_norm z).trans hz
  have hc : center.im = 1415 / 100 := by norm_num [center, Complex.mul_im]
  have hn : center + z - 1 ≠ 0 := by
    intro he
    have hu := congrArg Complex.im he
    rw [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.zero_im, hc] at hu
    linarith [(abs_le.mp him).1]
  have hn' : center + z - 1 - 1 ≠ 0 := by
    intro he
    have hu := congrArg Complex.im he
    simp only [Complex.sub_im, Complex.add_im, Complex.one_im, Complex.zero_im, hc] at hu
    linarith [(abs_le.mp him).1]
  have hd : DifferentiableAt ℂ (fun w : ℂ => center + w) z := by fun_prop
  have hd' : DifferentiableAt ℂ (fun w : ℂ => center + w - 1) z := by fun_prop
  have hf : DifferentiableAt ℂ diskEM (center + z) := diskEM_diff (center + z) hn
  have hg : DifferentiableAt ℂ diskEM (center + z - 1) :=
    diskEM_diff (center + z - 1) hn'
  constructor
  · exact DifferentiableAt.fun_comp' (𝕜 := ℂ) (x := z) (f := fun w : ℂ => center + w)
      (g := diskEM) hf hd
  · exact DifferentiableAt.fun_comp' (𝕜 := ℂ) (x := z) (f := fun w : ℂ => center + w - 1)
      (g := diskEM) hg hd'

private theorem emErrorA_diff :
    DifferentiableOn ℂ emErrorA (Metric.closedBall 0 (3 / 2)) := by
  intro z hz
  have ha : DifferentiableAt ℂ diskA z := by unfold diskA; fun_prop
  exact ((diskEM_both z hz).1.sub ha).differentiableWithinAt

private theorem emErrorJ_diff :
    DifferentiableOn ℂ emErrorJ (Metric.closedBall 0 (3 / 2)) := by
  intro z hz
  obtain ⟨hf, hg⟩ := diskEM_both z hz
  have hj : DifferentiableAt ℂ diskJ z := by unfold diskJ; fun_prop
  exact ((hf.sub hg).sub hj).differentiableWithinAt

theorem zetaEnclosures_of_em (h : DiskEMData) : ZetaEnclosures := by
  constructor
  · intro z hz
    have he := diskTaylor_bound emErrorA_diff h.first z hz
    rw [show riemannZeta (center + z) - diskA z =
      (riemannZeta (center + z) - diskEM (center + z)) + emErrorA z by
        unfold emErrorA; ring]
    exact (norm_add_le _ _).trans ((add_le_add (h.remainder z hz).1 he).trans (by norm_num))
  · intro z hz
    obtain ⟨ha, hb⟩ := h.remainder z hz
    have he := diskTaylor_bound emErrorJ_diff h.second z hz
    rw [show diskDen (center + z) - diskJ z =
      ((riemannZeta (center + z) - diskEM (center + z)) -
        (riemannZeta (center + z - 1) - diskEM (center + z - 1))) + emErrorJ z by
          unfold diskDen emErrorJ; ring]
    exact (norm_add_le _ _).trans
      ((add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb)) he).trans (by norm_num))

end BKQ
end
