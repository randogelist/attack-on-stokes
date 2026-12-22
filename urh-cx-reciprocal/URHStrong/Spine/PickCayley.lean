import URHStrong.Spine.PickSchur

/-! Conversion from the real positive kernel to the disk interpolation problem.
Normalizing at the first sample retains a bound independent of the block size. -/
set_option autoImplicit false
noncomputable section
namespace URHStrong.PickProof

variable {n : ℕ}

def J (x h : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (h i + h j)/(x i + x j)

theorem J_nonneg {x h : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hp : ps (J x h)) (i : Fin n) : 0 ≤ h i := by
  have hi := ps_diag hp i
  unfold J at hi
  have he := (le_div_iff₀ (add_pos (hx i) (hx i))).mp hi
  linarith only [he]

theorem J_zero {x h : Fin (n+1) → ℝ} (hx : ∀ i, 0 < x i)
    (hp : ps (J x h)) (ha : h 0 = 0) (i : Fin (n+1)) : h i = 0 := by
  have sym (k l : Fin (n+1)) : J x h k l = J x h l k := by
    unfold J
    rw [add_comm (h k) (h l), add_comm (x k) (x l)]
  have he : J x h 0 0 = 0 := by simp [J, ha]
  have hz := ps_zero_row hp sym he i
  unfold J at hz
  have hi : h 0 + h i = 0 :=
    (div_eq_zero_iff.mp hz).resolve_right (add_pos (hx 0) (hx i)).ne'
  rwa [ha, zero_add] at hi

theorem J_to_K {x h : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hp : ps (J x h)) {a : ℝ} (ha : 0 < a) :
    ps (K x (fun i => ratio a (h i))) := by
  let c : Fin n → ℝ := fun i => (h i + a)⁻¹
  have he : K x (fun i => ratio a (h i)) =
      fun i j => (2*a) * c i * J x h i j * c j := by
    funext i j
    have hi := add_pos_of_nonneg_of_pos (J_nonneg hx hp i) ha
    have hj := add_pos_of_nonneg_of_pos (J_nonneg hx hp j) ha
    exact scaled_entry (h i-a) (h j-a) (2*a) (h i+h j) (x i+x j)
      hi.ne' hj.ne' (by ring)
  rw [he]
  exact ps_scale hp c (2*a) (by positivity)

def lift (a : ℝ) (z : ℂ) : ℂ := (a : ℂ) * ((1+z)/(1-z))

theorem lift_value {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    lift a (ratio a b : ℂ) = b := by
  have hp := add_pos_of_nonneg_of_pos hb ha
  have he : 1 - ratio a b = 2*a/(b+a) := by
    unfold ratio
    field_simp <;> ring
  have hf : a * ((1 + ratio a b)/(1 - ratio a b)) = b := by
    rw [he]
    unfold ratio
    field_simp <;> ring
  simpa only [lift, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_one] using congrArg (fun t : ℝ => (t : ℂ)) hf

private theorem den_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < ‖1-z‖ := by
  have he := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one] at he
  exact (sub_pos.mpr hz).trans_le he

theorem lift_diff (a : ℝ) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g rightDomain) (hb : ∀ s ∈ rightDomain, ‖g s‖ < 1) :
    DifferentiableOn ℂ (fun s => lift a (g s)) rightDomain := by
  have h₁ : DifferentiableOn ℂ (fun s => 1 + g s) rightDomain :=
    (differentiableOn_const (1 : ℂ)).add hg
  have h₂ : DifferentiableOn ℂ (fun s => 1 - g s) rightDomain :=
    (differentiableOn_const (1 : ℂ)).sub hg
  have hn : ∀ s ∈ rightDomain, 1 - g s ≠ 0 :=
    fun s hs => norm_pos_iff.mp (den_pos (hb s hs))
  exact (h₁.div h₂ hn).const_mul (a : ℂ)

theorem lift_re {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ < 1) :
    0 ≤ (lift a z).re := by
  have hs : ‖z‖^2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hz.le
  rw [Complex.sq_norm, Complex.normSq_apply] at hs
  rw [lift, Complex.re_ofReal_mul, Complex.div_re, ← add_div]
  refine mul_nonneg ha.le (div_nonneg ?_ (Complex.normSq_nonneg _))
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im]
  linarith only [hs]

theorem lift_bound {a : ℝ} (ha : 0 < a) {z : ℂ} {r : ℝ}
    (hz : ‖z‖ ≤ r) (hr : r < 1) : ‖lift a z‖ ≤ 4*a/(1-r^2) := by
  have h₁ := norm_sub_norm_le (1 : ℂ) z
  have h₂ := norm_add_le (1 : ℂ) z
  rw [norm_one] at h₁ h₂
  have h₃ : 0 < 1-r^2 :=
    sub_pos.mpr (pow_lt_one₀ ((norm_nonneg z).trans hz) hr (by decide))
  have h₄ : 1-r^2 ≤ 2 * ‖1-z‖ := by linarith only [h₁, hz, sq_nonneg (1-r)]
  have h₅ : ‖1+z‖ ≤ 2 := by linarith only [h₂, hz, hr]
  have hb : ‖1+z‖ / ‖1-z‖ ≤ 4/(1-r^2) := by
    apply (div_le_div_iff₀ (den_pos (hz.trans_lt hr)) h₃).mpr
    linarith only [mul_le_mul_of_nonneg_right h₅ h₃.le, h₄]
  rw [lift, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, norm_div]
  exact (mul_le_mul_of_nonneg_left hb ha.le).trans_eq (by ring)

theorem solve_positive {x h : Fin (n+1) → ℝ} (hx : ∀ i, 0 < x i)
    (hi : Function.Injective x) (hp : ps (J x h)) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f rightDomain ∧
      (∀ s ∈ rightDomain, 0 ≤ (f s).re) ∧
      (∀ i, f (point (x i)) = (h i : ℂ)) ∧
      ∀ s ∈ rightDomain, ‖f s‖ ≤ 4 * h 0 / (1 - ‖phi (x 0) s‖^2) := by
  rcases (J_nonneg hx hp 0).eq_or_lt with he | ha
  · refine ⟨fun _ => 0, differentiableOn_const _, ?_, ?_, ?_⟩
    · intro s _
      simp
    · intro i
      simp only [J_zero hx hp he.symm i, Complex.ofReal_zero]
    · intro s _
      simp [← he]
  · let w : Fin (n+1) → ℝ := fun i => ratio (h 0) (h i)
    have hw : w 0 = 0 := by simp [w, ratio]
    have hw' : ps (K x w) := J_to_K hx hp ha
    obtain ⟨g, hg, hb, hv⟩ := solve_zero (solve n) hx hi hw' hw
    have hlt : ∀ s ∈ rightDomain, ‖g s‖ < 1 :=
      fun s hs => (hb s hs).trans_lt (phi_disc (hx 0) hs).2
    refine ⟨fun s => lift (h 0) (g s), lift_diff _ hg hlt,
      fun s hs => lift_re ha (hlt s hs), ?_, ?_⟩
    · intro i
      change lift (h 0) (g (point (x i))) = (h i : ℂ)
      rw [hv i]
      exact lift_value ha (J_nonneg hx hp i)
    · intro s hs
      exact lift_bound ha (hb s hs) (phi_disc (hx 0) hs).2

end URHStrong.PickProof
end
