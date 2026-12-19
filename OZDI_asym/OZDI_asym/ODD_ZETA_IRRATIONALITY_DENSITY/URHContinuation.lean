import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Analytic continuation of a real reciprocal identity and reflection for ζ. -/

noncomputable section

namespace Secondgen.Admission.OddURH

open Set

private theorem punctured_preconnected :
    IsPreconnected ({z : ℂ | z.re < 5 / 4} ∩ ({1} : Set ℂ)ᶜ) := by
  let A := {z : ℂ | z.re < 1}
  let B := {z : ℂ | z.re < 5 / 4} ∩ {z : ℂ | 0 < z.im}
  let C := {z : ℂ | z.re < 5 / 4} ∩ {z : ℂ | z.im < 0}
  let D := {z : ℂ | z.re < 5 / 4} ∩ {z : ℂ | 1 < z.re}
  have hA : IsPreconnected A := (convex_halfSpace_re_lt 1).isPreconnected
  have hB : IsPreconnected B :=
    ((convex_halfSpace_re_lt (5 / 4)).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hC : IsPreconnected C :=
    ((convex_halfSpace_re_lt (5 / 4)).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hD : IsPreconnected D :=
    ((convex_halfSpace_re_lt (5 / 4)).inter (convex_halfSpace_re_gt 1)).isPreconnected
  have hAB : IsPreconnected (A ∪ B) :=
    IsPreconnected.union Complex.I (by simp [A]) (by norm_num [B]) hA hB
  have hABC : IsPreconnected (A ∪ B ∪ C) :=
    IsPreconnected.union (-Complex.I) (Or.inl (by simp [A])) (by norm_num [C]) hAB hC
  have hU : IsPreconnected (A ∪ B ∪ C ∪ D) :=
    IsPreconnected.union (9 / 8 + Complex.I)
      (Or.inl (Or.inr (by norm_num [B]))) (by norm_num [D]) hABC hD
  have heq : {z : ℂ | z.re < 5 / 4} ∩ ({1} : Set ℂ)ᶜ = A ∪ B ∪ C ∪ D := by
    ext z
    simp only [A, B, C, D, mem_inter_iff, mem_ofPred_eq, mem_compl_iff,
      mem_singleton_iff, mem_union, Complex.ext_iff, Complex.one_re, Complex.one_im]
    constructor
    · rintro ⟨hl, hn⟩
      rcases lt_trichotomy z.re 1 with h | h | h
      · exact Or.inl (Or.inl (Or.inl h))
      · rcases lt_or_gt_of_ne (show z.im ≠ 0 from fun e => hn ⟨h, e⟩) with hi | hi
        · exact Or.inl (Or.inr ⟨hl, hi⟩)
        · exact Or.inl (Or.inl (Or.inr ⟨hl, hi⟩))
      · exact Or.inr ⟨hl, h⟩
    · rintro (((ha | ⟨hl, hb⟩) | ⟨hl, hc⟩) | ⟨hl, hd⟩)
      · exact ⟨by linarith, fun e => ha.ne e.1⟩
      · exact ⟨hl, fun e => hb.ne e.2.symm⟩
      · exact ⟨hl, fun e => hc.ne e.2⟩
      · exact ⟨hl, fun e => hd.ne e.1.symm⟩
  rw [heq]
  exact hU

/-- Continue the reciprocal identity in the variable z = (3 - s) / 2.
The point z = 1 is omitted to allow a pole of F at s = 1. -/
theorem right_zero_free {F H : ℂ → ℂ}
    (hF : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → DifferentiableAt ℂ F s)
    (hH : DifferentiableOn ℂ H {z : ℂ | z.re < 5 / 4})
    (hreal : ∀ x : ℝ, 0 < x → x < 1 → F (3 - 2 * (x : ℂ)) * H x = 1)
    {s : ℂ} (hs : 1 / 2 < s.re) (hne : s ≠ 1) : F s ≠ 0 := by
  let U := {z : ℂ | z.re < 5 / 4} ∩ ({1} : Set ℂ)ᶜ
  let P : ℂ → ℂ := fun z => F (3 - 2 * z) * H z
  have hopen : IsOpen {z : ℂ | z.re < 5 / 4} :=
    isOpen_lt Complex.continuous_re continuous_const
  have ha : AnalyticOnNhd ℂ P U := by
    refine DifferentiableOn.analyticOnNhd ?_ (hopen.inter isOpen_compl_singleton)
    intro z hz
    have hlt : z.re < 5 / 4 := hz.1
    have hz1 : z ≠ 1 := hz.2
    have hright : 1 / 2 < (3 - 2 * z).re := by
      simp [Complex.mul_re]
      linarith
    have hpole : 3 - 2 * z ≠ 1 := by
      intro e
      apply hz1
      linear_combination -e / 2
    have hlin : DifferentiableAt ℂ (fun t : ℂ => 3 - 2 * t) z :=
      (differentiableAt_const (𝕜 := ℂ) (x := z) (3 : ℂ)).sub
        ((differentiableAt_const (2 : ℂ)).mul differentiableAt_id)
    have hd := (hF _ hright hpole).comp z (f := fun t : ℂ => 3 - 2 * t) hlin
    exact (hd.mul (hH.differentiableAt (hopen.mem_nhds hz.1))).differentiableWithinAt
  have hacc : (0 : ℂ) ∈ closure ({z | P z = 1} \ {0}) := by
    have hr : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨le_rfl, zero_le_one⟩
    have hc := mem_closure_image Complex.continuous_ofReal.continuousAt hr
    rw [Complex.ofReal_zero] at hc
    refine closure_mono ?_ hc
    rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨hreal x hx hx', Complex.ofReal_ne_zero.mpr hx.ne'⟩
  have heq : EqOn P (fun _ => 1) U :=
    ha.eqOn_of_preconnected_of_mem_closure analyticOnNhd_const punctured_preconnected
      (show (0 : ℂ) ∈ U by norm_num [U]) hacc
  have hmem : (3 - s) / 2 ∈ U := by
    constructor
    · change ((3 - s) / 2).re < 5 / 4
      simp only [Complex.div_ofNat_re, Complex.sub_re, Complex.re_ofNat]
      linarith
    · change (3 - s) / 2 ≠ 1
      intro e
      apply hne
      linear_combination -2 * e
  have hp : F (3 - 2 * ((3 - s) / 2)) * H ((3 - s) / 2) = 1 := heq hmem
  rw [show 3 - 2 * ((3 - s) / 2) = s by ring] at hp
  intro hz
  rw [hz, zero_mul] at hp
  exact zero_ne_one hp

/-- Reflect nontrivial zeros using the completed functional equation. -/
theorem zeta_RH
    (h : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) : RiemannHypothesis := by
  intro s hz htriv hs1
  rcases lt_trichotomy s.re (1 / 2) with hl | he | hr
  · exfalso
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at hz
      norm_num at hz
    have hg : Complex.Gammaℝ s ≠ 0 := by
      intro e
      obtain ⟨n, hn⟩ := Complex.Gammaℝ_eq_zero_iff.mp e
      cases n with
      | zero => exact hs0 (by simpa using hn)
      | succ n => exact htriv ⟨n, by simpa only [Nat.cast_succ, neg_mul] using hn⟩
    rw [riemannZeta_def_of_ne_zero hs0] at hz
    have hc : completedRiemannZeta s = 0 := (div_eq_zero_iff.mp hz).resolve_right hg
    have hright : 1 / 2 < (1 - s).re := by
      rw [Complex.sub_re, Complex.one_re]
      linarith
    have hne : 1 - s ≠ 1 := by
      intro e
      apply hs0
      linear_combination -e
    apply h (1 - s) hright hne
    rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hs1.symm),
      completedRiemannZeta_one_sub, hc, zero_div]
  · exact he
  · exact (h s hr hs1 hz).elim

end Secondgen.Admission.OddURH
