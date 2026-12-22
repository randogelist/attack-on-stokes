import URHStrong.Spine.PickGram

/-! Half-plane and disk maps for the finite Schur algorithm. -/
set_option autoImplicit false
noncomputable section
namespace URHStrong.PickProof

def point (x : ℝ) : ℂ := (x : ℂ) + 1/2

def phi (a : ℝ) (s : ℂ) : ℂ := (s - 1/2 - a) / (s - 1/2 + a)

theorem phi_point (a x : ℝ) : phi a (point x) = (ratio a x : ℂ) := by
  simp only [phi, point, add_sub_cancel_right, ratio, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_sub]

private theorem ratio_disc {u v : ℂ} (hp : 0 < ‖v‖^2 - ‖u‖^2) :
    v ≠ 0 ∧ ‖u/v‖ < 1 := by
  have h : ‖u‖ < ‖v‖ := by
    by_contra! h
    exact (not_le_of_gt hp) (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) h 2))
  have hv := (norm_nonneg u).trans_lt h
  exact ⟨norm_pos_iff.mp hv, by rw [norm_div]; exact (div_lt_one₀ hv).mpr h⟩

theorem phi_gap (a : ℝ) (s : ℂ) :
    ‖s - 1/2 + a‖^2 - ‖s - 1/2 - a‖^2 = 4*a*(s.re - 1/2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

theorem phi_disc {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : s ∈ rightDomain) :
    s - 1/2 + a ≠ 0 ∧ ‖phi a s‖ < 1 := by
  unfold phi
  apply ratio_disc
  rw [phi_gap]
  exact mul_pos (mul_pos (by norm_num) ha) (sub_pos.mpr hs)

theorem phi_diff {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (phi a) rightDomain := by
  have hn : DifferentiableOn ℂ (fun s : ℂ => s - 1/2 - a) rightDomain := by fun_prop
  have hd : DifferentiableOn ℂ (fun s : ℂ => s - 1/2 + a) rightDomain := by fun_prop
  exact hn.div hd (fun _ hs => (phi_disc ha hs).1)

/-- Undo a real disk automorphism. -/
def psi (a : ℝ) (z : ℂ) : ℂ := (a + z) / (1 + a*z)

theorem psi_disc {a : ℝ} (ha : a^2 < 1) {z : ℂ} (hz : ‖z‖ < 1) :
    1 + (a : ℂ)*z ≠ 0 ∧ ‖psi a z‖ < 1 := by
  have he : ‖1 + (a : ℂ)*z‖^2 - ‖(a : ℂ) + z‖^2 = (1-a^2)*(1-‖z‖^2) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.ofReal_re, Complex.ofReal_im,
      Complex.one_re, Complex.one_im]
    ring
  unfold psi
  apply ratio_disc
  rw [he]
  have h : ‖z‖^2 < 1 := pow_lt_one₀ (norm_nonneg z) hz (by decide)
  exact mul_pos (sub_pos.mpr ha) (sub_pos.mpr h)

theorem psi_diff {a : ℝ} (ha : a^2 < 1) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g rightDomain) (hb : ∀ s ∈ rightDomain, ‖g s‖ < 1) :
    DifferentiableOn ℂ (fun s => psi a (g s)) rightDomain := by
  have hn : DifferentiableOn ℂ (fun s => (a : ℂ) + g s) rightDomain :=
    (differentiableOn_const (a : ℂ)).add hg
  have hd : DifferentiableOn ℂ (fun s => 1 + (a : ℂ)*g s) rightDomain :=
    (differentiableOn_const (1 : ℂ)).add (hg.const_mul (a : ℂ))
  exact hn.div hd (fun s hs => (psi_disc ha (hb s hs)).1)

theorem psi_value {a b : ℝ} (ha : a^2 < 1) (hb : b^2 ≤ 1) :
    psi a (reduce a b : ℂ) = b := by
  have h₁ := reduce_pos ha hb
  have h₂ : 0 < 1-a^2 := sub_pos.mpr ha
  have he : 1 + a * reduce a b = (1 - a^2)/(1-a*b) := by
    unfold reduce
    field_simp <;> ring
  have hf : (a + reduce a b) / (1 + a*reduce a b) = b := by
    rw [he]
    unfold reduce
    field_simp <;> ring
  simpa only [psi, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_one] using congrArg (fun t : ℝ => (t : ℂ)) hf

end URHStrong.PickProof
end
