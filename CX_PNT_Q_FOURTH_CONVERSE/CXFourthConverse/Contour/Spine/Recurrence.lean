import CXFourthConverse.Contour.Spine.Basic

/-! A two-unit shift of the symmetrized logarithmic derivative. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

open Filter
open scoped Topology

private theorem outside_nat {s : ℂ} (h : s.im ≠ 0 ∨ s.re < 0) (n : ℕ) :
    s ≠ (n : ℂ) := by
  intro he
  subst s
  rcases h with hi | hr
  · exact hi (by simp)
  · exact (not_lt_of_ge (Nat.cast_nonneg n : (0 : ℝ) ≤ n)) (by simpa using hr)

private theorem twoPi_ne : 2 * (Real.pi : ℂ) ≠ 0 :=
  mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)

/-- Multiply the two functional equations before taking logarithmic derivatives.
No cancellation of a trigonometric factor is needed. -/
private theorem zeta_shift_product (s : ℂ) (hs : s.im ≠ 0 ∨ s.re < 0) :
    riemannZeta (s - 2) * riemannZeta (1 - s) * (2 * (Real.pi : ℂ)) ^ 2 =
      ((s - 1) * (s - 2) * (riemannZeta s * riemannZeta (1 - (s - 2)))) * (-1) := by
  let z := 1 - s
  have hz : ∀ n : ℕ, z ≠ -(n : ℂ) := by
    intro n hn
    apply outside_nat hs (n + 1)
    dsimp only [z] at hn
    push_cast
    linear_combination -hn
  have hz' : ∀ n : ℕ, z + 2 ≠ -(n : ℂ) := by
    intro n hn
    apply hz (n + 2)
    push_cast
    linear_combination hn
  have hz_one : z ≠ 1 := by
    intro he
    apply outside_nat hs 0
    dsimp only [z] at he
    push_cast
    linear_combination -he
  have hz_zero : z ≠ 0 := by simpa using hz 0
  have hz_next : z + 1 ≠ 0 := by
    intro he
    apply hz 1
    push_cast
    linear_combination he
  have hz_two : z + 2 ≠ 1 := by
    intro he
    apply hz_next
    linear_combination he
  have h₀ := riemannZeta_one_sub hz hz_one
  have h₂ := riemannZeta_one_sub hz' hz_two
  rw [show 1 - z = s by dsimp only [z]; ring] at h₀
  rw [show 1 - (z + 2) = s - 2 by dsimp only [z]; ring] at h₂
  try push_cast at h₀ h₂
  have hg : Complex.Gamma (z + 2) = (z + 1) * (z * Complex.Gamma z) := by
    rw [show z + 2 = z + 1 + 1 by ring, Complex.Gamma_add_one _ hz_next,
      Complex.Gamma_add_one _ hz_zero]
  have hc : Complex.cos ((Real.pi : ℂ) * (z + 2) / 2) =
      -Complex.cos ((Real.pi : ℂ) * z / 2) := by
    rw [show (Real.pi : ℂ) * (z + 2) / 2 = (Real.pi : ℂ) * z / 2 + Real.pi by ring,
      Complex.cos_add_pi]
  have hp : (2 * (Real.pi : ℂ)) ^ (-(z + 2)) * (2 * (Real.pi : ℂ)) ^ 2 =
      (2 * (Real.pi : ℂ)) ^ (-z) := by
    rw [← Complex.cpow_two, ← Complex.cpow_add _ _ twoPi_ne,
      show -(z + 2) + 2 = -z by ring]
  rw [show 1 - (s - 2) = z + 2 by dsimp only [z]; ring, h₂, h₀, hg, hc, ← hp]
  dsimp only [z]
  ring

private abbrev logAt (f : ℂ → ℂ) (s d : ℂ) : Prop :=
  f s ≠ 0 ∧ DifferentiableAt ℂ f s ∧ logDeriv f s = d

private theorem logAt_mul {f g : ℂ → ℂ} {s a b : ℂ}
    (hf : logAt f s a) (hg : logAt g s b) :
    logAt (fun z => f z * g z) s (a + b) := by
  refine ⟨mul_ne_zero hf.1 hg.1, hf.2.1.mul hg.2.1, ?_⟩
  rw [logDeriv_mul s hf.1 hg.1 hf.2.1 hg.2.1, hf.2.2, hg.2.2]

private theorem logAt_sub {s c : ℂ} (h : s ≠ c) :
    logAt (fun z => z - c) s (1 / (s - c)) := by
  have hd := (hasDerivAt_id' s).sub_const c
  refine ⟨sub_ne_zero.mpr h, hd.differentiableAt, ?_⟩
  rw [logDeriv_apply, hd.deriv]

private theorem logAt_zeta {g : ℂ → ℂ} {s a : ℂ}
    (hd : HasDerivAt g a s) (h : g s ≠ 1) (hn : riemannZeta (g s) ≠ 0) :
    logAt (fun z => riemannZeta (g z)) s (zD (g s) * a) := by
  have hζ := differentiableAt_riemannZeta h
  refine ⟨hn, hζ.comp s hd.differentiableAt, ?_⟩
  change logDeriv (riemannZeta ∘ g) s = logDeriv riemannZeta (g s) * a
  rw [logDeriv_comp (g := g) (x := s) hζ hd.differentiableAt, hd.deriv]

private theorem logAt_compare {f g : ℂ → ℂ} {s a b c : ℂ}
    (hf : logAt f s a) (hg : logAt g s b) (hc : c ≠ 0)
    (he : (fun z => f z * c) =ᶠ[𝓝 s] (fun z => g z * (-1))) : a = b := by
  have h := (logDeriv_congr_nhds he).eq_of_nhds
  rw [logDeriv_mul_const s c hc, logDeriv_mul_const s (-1 : ℂ) (by norm_num),
    hf.2.2, hg.2.2] at h
  exact h

theorem symD_step (s : ℂ) (ha : s.re ≤ 3 / 2) (hb : s.im ≠ 0 ∨ s.re < 0)
    (h1 : riemannZeta s ≠ 0) (h2 : riemannZeta (1 - s) ≠ 0)
    (h3 : riemannZeta (s - 2) ≠ 0) (h4 : riemannZeta (1 - (s - 2)) ≠ 0) :
    symD (s - 2) = symD s + 1 / (s - 1) + 1 / (s - 2) := by
  have hs0 : s ≠ 0 := by simpa using outside_nat hb 0
  have hs1 : s ≠ 1 := by simpa using outside_nat hb 1
  have hs2 : s ≠ 2 := by simpa using outside_nat hb 2
  have hA : 1 - s ≠ 1 := by
    intro he
    apply hs0
    linear_combination -he
  have hB : s - 2 ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num at hr
    linarith only [ha, hr]
  have hC : 1 - (s - 2) ≠ 1 := by
    intro he
    apply hs2
    linear_combination -he
  have hZ : logAt riemannZeta s (zD s) := ⟨h1, differentiableAt_riemannZeta hs1, rfl⟩
  have hA' := logAt_zeta ((hasDerivAt_id' s).const_sub 1) hA h2
  have hB' := logAt_zeta ((hasDerivAt_id' s).sub_const 2) hB h3
  have hC' := logAt_zeta (((hasDerivAt_id' s).sub_const 2).const_sub 1) hC h4
  have hopen : IsOpen {z : ℂ | z.im ≠ 0 ∨ z.re < 0} :=
    (isOpen_ne_fun Complex.continuous_im (continuous_const (y := (0 : ℝ)))).union
      (isOpen_lt Complex.continuous_re (continuous_const (y := (0 : ℝ))))
  have hnb : ∀ᶠ z : ℂ in 𝓝 s, z.im ≠ 0 ∨ z.re < 0 := hopen.mem_nhds hb
  have he := logAt_compare (logAt_mul hB' hA')
    (logAt_mul (logAt_mul (logAt_sub hs1) (logAt_sub hs2)) (logAt_mul hZ hC'))
    (pow_ne_zero 2 twoPi_ne) (by
      filter_upwards [hnb] with z hz
      exact zeta_shift_product z hz)
  change zD (s - 2) * 1 + zD (1 - s) * (-1) =
    (1 / (s - 1) + 1 / (s - 2)) + (zD s + zD (1 - (s - 2)) * (-1)) at he
  unfold symD
  linear_combination he

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour
end
