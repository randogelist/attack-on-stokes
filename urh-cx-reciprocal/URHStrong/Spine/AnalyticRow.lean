import URHStrong.Spine.Analytics

/-!
Symmetrize by multiplying the row by its conjugate reflection. At a real
sample the logarithmic derivative of this product is twice the real datum.
Only the far half-plane is used for dividing by the product.
-/
set_option autoImplicit false
noncomputable section

namespace URHStrong.Exclusion
open scoped ComplexConjugate

def far : Set ℂ := {z : ℂ | 4 < z.re}

theorem right_open : IsOpen rightDomain :=
  isOpen_lt continuous_const Complex.continuous_re

theorem far_open : IsOpen far :=
  isOpen_lt continuous_const Complex.continuous_re

theorem far_right : far ⊆ rightDomain := by
  intro z hz
  change 4 < z.re at hz
  change (1:ℝ)/2 < z.re
  linarith

theorem node_far (i : ℕ) : node i ∈ far := by
  change 4 < (node i).re
  simp only [node, Complex.add_re, Complex.re_ofNat, Complex.natCast_re]
  linarith [Nat.cast_nonneg (α := ℝ) i]

def paired (r : Row) : ℂ → ℂ := r.G * (conj ∘ r.G ∘ conj)

def q (r : Row) (z : ℂ) : ℂ := deriv (paired r) z / (2 * paired r z)

theorem paired_diff {r : Row} (hr : Regular r) :
    DifferentiableOn ℂ (paired r) rightDomain := by
  refine hr.1.mul ?_
  intro z hz
  have hc : conj z ∈ rightDomain := by
    change (1:ℝ)/2 < (conj z).re
    exact hz
  exact (differentiableAt_conj_conj_iff.mpr
    (hr.1.differentiableAt (right_open.mem_nhds hc))).differentiableWithinAt

theorem paired_ne {r : Row} (hr : Regular r) {z : ℂ} (hz : z ∈ far) :
    paired r z ≠ 0 := by
  obtain ⟨C, _, h⟩ := hr.2
  change 4 < z.re at hz
  have hc : 4 ≤ (conj z).re := hz.le
  exact mul_ne_zero (h z hz.le).1 (by
    change conj (r.G (conj z)) ≠ 0
    intro he
    apply (h (conj z) hc).1
    simpa using congrArg (fun t : ℂ => conj t) he)

theorem q_diff {r : Row} (hr : Regular r) :
    DifferentiableOn ℂ (q r) far := by
  have hp := paired_diff hr
  exact ((hp.deriv right_open).mono far_right).div
    ((differentiableOn_const (2:ℂ)).mul (hp.mono far_right))
    (fun z hz => mul_ne_zero (by norm_num) (paired_ne hr hz))

theorem q_eq {r : Row} (hr : Regular r) {z : ℂ} (hz : z ∈ far) :
    q r z = (deriv r.G z / r.G z + conj (deriv r.G (conj z) / r.G (conj z))) / 2 := by
  have h₁ := hr.1.differentiableAt (right_open.mem_nhds (far_right hz))
  have h₂ : DifferentiableAt ℂ (conj ∘ r.G ∘ conj) z :=
    differentiableAt_conj_conj_iff.mpr
      (hr.1.differentiableAt (right_open.mem_nhds (show conj z ∈ rightDomain from far_right hz)))
  have hp : r.G z * conj (r.G (conj z)) ≠ 0 := paired_ne hr hz
  have hx := left_ne_zero_of_mul hp
  have hy := right_ne_zero_of_mul hp
  unfold q paired
  rw [(h₁.hasDerivAt.mul h₂.hasDerivAt).deriv, deriv_conj_conj, map_div₀]
  simp only [Function.comp_apply, Pi.mul_apply]
  field_simp <;> ring

theorem q_bound {r : Row} (hr : Regular r) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ far, ‖q r z‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := hr.2
  refine ⟨C, hC, fun z hz => ?_⟩
  rw [q_eq hr hz, norm_div, Complex.norm_ofNat]
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
  change 4 < z.re at hz
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj]
  have hc : 4 ≤ (conj z).re := hz.le
  linarith only [(h z hz.le).2, (h (conj z) hc).2]

theorem q_node {r : Row} (hr : Regular r) (i : ℕ) :
    q r (node i) = ((deriv r.G (node i) / r.G (node i)).re : ℂ) := by
  rw [q_eq hr (node_far i), show conj (node i) = node i by simp [node]]
  generalize deriv r.G (node i) / r.G (node i) = a
  apply (div_eq_iff (by norm_num : (2:ℂ) ≠ 0)).mpr
  ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

end URHStrong.Exclusion
end
