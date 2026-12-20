import CXFourthConverse.Sharp.Spine.Formula
import RiemannHypothesis.Xi.ZetaMultiplicityBridge

/-!
Comparison of the conductor-one truncation with the canonical xi divisor.
Each box zero contributes one occurrence per unit of analytic order.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

open OverflowResidueRH RHRed.Box

def occWeight (i : EntireXiPullbackZeroOccurrence) : ℝ :=
  1 / ((entireXiPullbackZeroOccurrenceLoc i).re^2 + 1/4)

private theorem shift_im {z : ℂ} (h : z.re = 1/2) :
    (1/2 : ℂ) + Complex.I * (z.im : ℂ) = z := by
  have hr : (1/2 : ℂ) = (z.re : ℂ) := by rw [h]; norm_num
  rw [hr, mul_comm Complex.I, Complex.re_add_im]

private theorem pullback_zero_in_box (hrh : _root_.RiemannHypothesis)
    {T : ℝ} {z : ℂ} (hz : z ∈ zeros T) : EntireXiPullback (z.im : ℂ) = 0 := by
  have hs := shift_im (RHRed.FourthConverse.zero_re_of_rh hrh hz)
  obtain ⟨hpos, hlt, _, hzero⟩ := hz
  unfold EntireXiPullback
  rw [hs]
  apply entireRiemannXi_eq_zero_of_nontrivial_zeta_zero
  · simpa only [DirichletCharacter.LFunction_modOne_eq] using hzero
  · rintro ⟨n, he⟩
    have hc : z = (((-2 : ℝ) * ((n : ℝ) + 1) : ℝ) : ℂ) := by
      push_cast
      exact he
    rw [hc, Complex.ofReal_re] at hpos
    linarith only [hpos, Nat.cast_nonneg (α := ℝ) n]
  · intro he
    rw [he, Complex.one_re] at hlt
    exact (lt_irrefl _ hlt)

/-- A bound for every finite subfamily of the canonical nonzero occurrences
controls every conductor-one box, with the original analytic multiplicities. -/
theorem box_of_occurrences (hrh : _root_.RiemannHypothesis)
    (h0 : EntireXiPullback 0 ≠ 0)
    (hb : ∀ F : Finset EntireXiPullbackZeroOccurrence, (∑ i ∈ F, occWeight i) ≤ 1/20) :
    XiMass := by
  classical
  intro T hT
  let Z := (zeros_finite hT).toFinset
  have hz (z : ↥Z) : z.1 ∈ zeros T := (zeros_finite hT).mem_toFinset.mp z.2
  have line (z : ↥Z) : z.1.re = 1/2 := RHRed.FourthConverse.zero_re_of_rh hrh (hz z)
  have hp (z : ↥Z) : EntireXiPullback (z.1.im : ℂ) = 0 :=
    pullback_zero_in_box hrh (hz z)
  have hn (z : ↥Z) : (z.1.im : ℂ) ≠ 0 := by
    intro he
    have h := hp z
    rw [he] at h
    exact h0 h
  let loc : ↥Z → EntireXiPullbackNonzeroZero := fun z => ⟨(z.1.im : ℂ), hp z, hn z⟩
  have shift (z : ↥Z) : (1/2 : ℂ) + Complex.I * (loc z).1 = z.1 := shift_im (line z)
  have inj : Function.Injective loc := by
    intro z w he
    apply Subtype.ext
    rw [← shift z, ← shift w, he]
  let n (z : ↥Z) := analyticOrderNatAt EntireXiPullback (loc z).1
  have hL : DirichletCharacter.LFunction RHRed.Box.principal = riemannZeta := by
    funext z
    simp only [DirichletCharacter.LFunction_modOne_eq]
  have multiplicity (z : ↥Z) : mult z.1 = (n z : ℝ) := by
    have h := entireXiPullback_analyticOrderNatAt_eq_riemannZeta_of_zero (loc z).2.1
    rw [shift z] at h
    unfold mult n
    rw [hL, h]
  let e : (Σ z : ↥Z, Fin (n z)) ↪ EntireXiPullbackZeroOccurrence :=
    { toFun := fun i => ⟨loc i.1, i.2⟩
      inj' := by
        rintro ⟨z, i⟩ ⟨w, j⟩ h
        have hzw : loc z = loc w :=
          congrArg (fun u : EntireXiPullbackZeroOccurrence => u.1) h
        have he : z = w := inj hzw
        subst w
        have hij : i = j :=
          Fin.ext (congrArg (fun u : EntireXiPullbackZeroOccurrence => u.2.val) h)
        rw [hij] }
  have fiber (z : ↥Z) :
      (∑ j : Fin (n z), occWeight (e ⟨z, j⟩)) = xiTerm z.1 := by
    have hs : ‖z.1‖^2 = z.1.im^2 + 1/4 := by
      rw [Complex.sq_norm, Complex.normSq_apply, line z]
      ring
    change (∑ _j : Fin (n z), (1 : ℝ) / (z.1.im^2 + 1/4)) = xiTerm z.1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      xiTerm, multiplicity z, line z, hs]
    ring
  calc
    _ = ∑ z : ↥Z, xiTerm z.1 := (Finset.sum_attach Z xiTerm).symm
    _ = ∑ i ∈ Finset.univ.map e, occWeight i := by
      rw [Finset.sum_map, Fintype.sum_sigma]
      exact Finset.sum_congr rfl fun z _ => (fiber z).symm
    _ ≤ _ := hb _

end Secondgen.Admission.OddURH.PrincipalFourth.Converse.Sharp

end
