import CXFourthConverse.Contour.Spine.Basic

/-! Evaluation of the real part of the finite contour residue sum. -/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

open RHRed.Box

private theorem residue_triv_re (j : ℕ) : (triv j).re = -2 * ((j : ℝ) + 1) := by
  have he : triv j = ((-2 * ((j : ℝ) + 1) : ℝ) : ℂ) := by
    simp only [triv, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  rw [he, Complex.ofReal_re]

private theorem residue_triv_left (j : ℕ) : (triv j).re < -1 := by
  rw [residue_triv_re]
  linarith only [Nat.cast_nonneg (α := ℝ) j]

private theorem residue_triv_injective : Function.Injective triv := by
  intro i j h
  have hr := congrArg Complex.re h
  rw [residue_triv_re, residue_triv_re] at hr
  have he : (i : ℝ) = (j : ℝ) := by linarith only [hr]
  exact_mod_cast he

private theorem residue_triv_mult (j : ℕ) : mult (triv j) = 1 := by
  have hz : DirichletCharacter.LFunction RHRed.Box.principal (triv j) = 0 := by
    rw [principal_eq]
    exact riemannZeta_neg_two_mul_nat_add_one j
  have hr : (triv j).re ≤ 0 := by linarith only [residue_triv_left j]
  have hm := (GlobalTheory.LFunction_zero_of_re_nonpos 1 RHRed.Box.principal
    primitive_one (triv j) hr hz).2.1
  unfold mult
  rw [hm, Nat.cast_one]

private theorem residue_triv_term (n j : ℕ) :
    primitiveTerm n (triv j) = trivialTerm n j := by
  have he : triv j + 1 = -((2 * j + 1 : ℕ) : ℂ) := by
    unfold triv
    push_cast
    ring
  have hp : (n : ℂ) ^ (triv j + 1) = ((n : ℂ) ^ (2 * j + 1))⁻¹ := by
    rw [he, Complex.cpow_neg, Complex.cpow_natCast]
  have hv : zeroTerm n (triv j) = (trivialTerm n j : ℂ) := by
    unfold zeroTerm
    rw [residue_triv_mult, Complex.ofReal_one, one_mul, hp, ← one_div, div_div, div_div]
    simp only [trivialTerm, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
    apply congrArg (fun w : ℂ => 1 / w)
    unfold triv
    ring
  change (zeroTerm n (triv j)).re = _
  rw [hv, Complex.ofReal_re]

private theorem residue_strip_bounds {T : ℝ} {hT : 2 ≤ T} {p : ℂ}
    (hp : p ∈ strip T hT) : 0 < p.re ∧ p.re < 1 := by
  have hz := (zeros_finite hT).mem_toFinset.mp hp
  exact ⟨hz.1, hz.2.1⟩

private theorem residue_left_of_mem {k : ℕ} {p : ℂ} (hp : p ∈ trivialSet k) :
    p.re < -1 := by
  unfold trivialSet at hp
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp
  exact residue_triv_left j

private theorem residue_distinct {k : ℕ} {T : ℝ} {hT : 2 ≤ T} {p : ℂ}
    (hp : p ∈ strip T hT ∪ trivialSet k) : p ≠ 1 ∧ p ≠ 0 ∧ p ≠ -1 := by
  have hr : (0 < p.re ∧ p.re < 1) ∨ p.re < -1 := by
    rcases Finset.mem_union.mp hp with hs | ht
    · exact Or.inl (residue_strip_bounds hs)
    · exact Or.inr (residue_left_of_mem ht)
  refine ⟨?_, ?_, ?_⟩ <;> intro he <;> rw [he] at hr <;> norm_num at hr

private theorem residue_zeros (n k : ℕ) (T : ℝ) (hT : 2 ≤ T) :
    (∑ p ∈ strip T hT ∪ trivialSet k, (residue n p).re) =
      -(∑ p ∈ strip T hT, primitiveTerm n p) - ∑ j ∈ Finset.range k, trivialTerm n j := by
  have hd : Disjoint (strip T hT) (trivialSet k) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hs ht
    linarith only [(residue_strip_bounds hs).1, residue_left_of_mem ht]
  calc
    _ = ∑ p ∈ strip T hT ∪ trivialSet k, -primitiveTerm n p := by
      refine Finset.sum_congr rfl ?_
      intro p hp
      obtain ⟨h₁, h₀, hm⟩ := residue_distinct hp
      change (residue n p).re = -(zeroTerm n p).re
      rw [residue, if_neg h₁, if_neg h₀, if_neg hm, Complex.neg_re]
    _ = _ := by
      rw [Finset.sum_union hd, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
      unfold trivialSet
      rw [Finset.sum_image residue_triv_injective.injOn]
      simp only [residue_triv_term, sub_eq_add_neg]

theorem residue_sum (n k : ℕ) (hn : 1 ≤ n) (T : ℝ) (hT : 2 ≤ T) :
    (∑ p ∈ poles k T hT, residue n p).re =
      (n : ℝ)^2 / 2 - (zD 0).re * (n : ℝ) + (zD (-1)).re -
        (∑ p ∈ strip T hT, primitiveTerm n p) - ∑ j ∈ Finset.range k, trivialTerm n j := by
  clear hn
  have hm : (-1 : ℂ) ∉ strip T hT ∪ trivialSet k :=
    fun hp => (residue_distinct hp).2.2 rfl
  have h₀ : (0 : ℂ) ∉ insert (-1) (strip T hT ∪ trivialSet k) := by
    intro hp
    rcases Finset.mem_insert.mp hp with he | hz
    · norm_num at he
    · exact (residue_distinct hz).2.1 rfl
  have h₁ : (1 : ℂ) ∉ insert 0 (insert (-1) (strip T hT ∪ trivialSet k)) := by
    intro hp
    rcases Finset.mem_insert.mp hp with he | hp
    · norm_num at he
    rcases Finset.mem_insert.mp hp with he | hz
    · norm_num at he
    · exact (residue_distinct hz).1 rfl
  have e₁ : (residue n 1).re = (n : ℝ)^2 / 2 := by
    have he : (n : ℂ)^2 / 2 = (((n : ℝ)^2 / 2 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
        Complex.ofReal_ofNat]
    rw [residue, if_pos rfl, he, Complex.ofReal_re]
  have e₀ : (residue n 0).re = -(zD 0).re * (n : ℝ) := by
    rw [residue, if_neg zero_ne_one, if_pos rfl, Complex.mul_re, Complex.neg_re,
      Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero]
  have em : (residue n (-1)).re = (zD (-1)).re := by
    norm_num [residue]
  unfold poles
  rw [Complex.re_sum, Finset.sum_insert h₁, Finset.sum_insert h₀, Finset.sum_insert hm,
    e₁, e₀, em, residue_zeros]
  ring

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp.Contour

end
