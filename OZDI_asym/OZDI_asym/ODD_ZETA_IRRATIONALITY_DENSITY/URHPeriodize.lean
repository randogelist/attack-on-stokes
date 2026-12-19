import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMoments
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Periodic continuation from an overlapping vertical strip

Rounding selects a representative in the closed central strip of width one.
The overlap identity allows a fixed translation on a neighborhood of each
point, including points whose real part is a half-integer.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter Topology

private def stripRep (z : ℂ) : ℂ := z - (round z.re : ℂ)

private theorem stripRep_re (z : ℂ) : |(stripRep z).re| ≤ 1 / 2 := by
  rw [stripRep, Complex.sub_re, Complex.intCast_re]
  exact abs_sub_round z.re

private theorem stripRep_mem (z : ℂ) : |(stripRep z).re| < 3 / 5 :=
  lt_of_le_of_lt (stripRep_re z) (by norm_num)

private theorem stripRep_norm (z : ℂ) : ‖stripRep z‖ ≤ ‖z‖ := by
  have hr : |z.re - (round z.re : ℝ)| ≤ |z.re| := by
    simpa only [Int.cast_zero, sub_zero] using round_le z.re 0
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [stripRep, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re,
    Complex.intCast_re, Complex.sub_im, Complex.intCast_im, sub_zero]
  exact add_le_add (by simpa only [sq] using sq_le_sq.mpr hr) le_rfl

private theorem stripRep_add_one (z : ℂ) : stripRep (z + 1) = stripRep z := by
  simp only [stripRep, Complex.add_re, Complex.one_re, round_add_one,
    Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]

private theorem strip_index_cases {z : ℂ} {m n : ℤ}
    (hm : |(z - (m : ℂ)).re| < 3 / 5) (hn : |(z - (n : ℂ)).re| < 3 / 5) :
    m = n ∨ m = n + 1 ∨ n = m + 1 := by
  rw [Complex.sub_re, Complex.intCast_re, abs_lt] at hm hn
  have hl : (-2 : ℝ) < (m : ℝ) - (n : ℝ) := by linarith only [hm.2, hn.1]
  have hu : (m : ℝ) - (n : ℝ) < 2 := by linarith only [hm.1, hn.2]
  have hl' : (-2 : ℤ) < m - n := by exact_mod_cast hl
  have hu' : m - n < 2 := by exact_mod_cast hu
  omega

private theorem strip_agree {F : ℂ → ℂ}
    (hp : ∀ z : ℂ, |z.re| < 3 / 5 → |(z - 1).re| < 3 / 5 → F z = F (z - 1))
    (z : ℂ) (m n : ℤ)
    (hm : |(z - (m : ℂ)).re| < 3 / 5) (hn : |(z - (n : ℂ)).re| < 3 / 5) :
    F (z - (m : ℂ)) = F (z - (n : ℂ)) := by
  rcases strip_index_cases hm hn with h | h | h
  · rw [h]
  · rw [h, Int.cast_add, Int.cast_one, sub_add_eq_sub_sub] at hm ⊢
    exact (hp _ hn hm).symm
  · rw [h, Int.cast_add, Int.cast_one, sub_add_eq_sub_sub] at hn ⊢
    exact hp _ hm hn

private theorem strip_eventually (z : ℂ) (n : ℤ)
    (hz : |(z - (n : ℂ)).re| < 3 / 5) :
    ∀ᶠ w : ℂ in 𝓝 z, |(w - (n : ℂ)).re| < 3 / 5 := by
  have ht : Continuous (fun w : ℂ => w - (n : ℂ)) :=
    continuous_id.sub continuous_const
  have hr : Continuous (fun w : ℂ => (w - (n : ℂ)).re) :=
    Complex.continuous_re.comp ht
  have hc : Continuous (fun w : ℂ => |(w - (n : ℂ)).re|) := by
    simpa only [Real.norm_eq_abs] using hr.norm
  have hs : IsOpen {w : ℂ | |(w - (n : ℂ)).re| < 3 / 5} :=
    isOpen_lt hc continuous_const
  exact hs.mem_nhds (x := z) hz

/-- Continue a holomorphic function across all integer translates of a
vertical strip, keeping control of the norm of the chosen representative. -/
theorem periodize_strip {F : ℂ → ℂ}
    (ha : ∀ z : ℂ, |z.re| < 3 / 5 → DifferentiableAt ℂ F z)
    (hp : ∀ z : ℂ, |z.re| < 3 / 5 → |(z - 1).re| < 3 / 5 → F z = F (z - 1)) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ Function.Periodic G 1 ∧
      (∀ z : ℂ, |z.re| < 3 / 5 → G z = F z) ∧
      (∀ z : ℂ, ∃ t : ℂ, |t.re| ≤ 1 / 2 ∧ ‖t‖ ≤ ‖z‖ ∧ G z = F t) := by
  let G : ℂ → ℂ := fun z => F (stripRep z)
  have agree (z : ℂ) (n : ℤ) (hn : |(z - (n : ℂ)).re| < 3 / 5) :
      G z = F (z - (n : ℂ)) :=
    strip_agree hp z (round z.re) n (stripRep_mem z) hn
  refine ⟨G, ?_, ?_, ?_, ?_⟩
  · intro z
    let n := round z.re
    have hz : |(z - (n : ℂ)).re| < 3 / 5 := stripRep_mem z
    have ht : DifferentiableAt ℂ (fun w : ℂ => w - (n : ℂ)) z :=
      differentiableAt_id.sub_const (n : ℂ)
    have hd := (ha _ hz).comp z (f := fun w : ℂ => w - (n : ℂ)) ht
    apply hd.congr_of_eventuallyEq
    exact (strip_eventually z n hz).mono fun w hw => agree w n hw
  · intro z
    exact congrArg F (stripRep_add_one z)
  · intro z hz
    simpa only [Int.cast_zero, sub_zero] using
      agree z 0 (by simpa only [Int.cast_zero, sub_zero] using hz)
  · intro z
    exact ⟨stripRep z, stripRep_re z, stripRep_norm z, rfl⟩

#print axioms periodize_strip

end Secondgen.Admission.OddURH

end
