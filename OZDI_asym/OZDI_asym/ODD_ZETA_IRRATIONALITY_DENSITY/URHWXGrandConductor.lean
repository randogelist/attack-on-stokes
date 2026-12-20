import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandHurwitz
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeEulerTwist

/-!
# Conductor factors and the entire Dirichlet completion

For a nonprincipal character both polar corrections vanish separately.
At a principal character the normalization is xi. The result holds on
the entire plane and allows any fixed imaginary shift.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

namespace Envelope

open HurwitzZeta LanglandsAssembly.AHVRPNTSharpCutoff TheEndOfRH

variable {N : ℕ} [NeZero N]

theorem conductor (N : ℕ) [NeZero N] (g : ℂ → ℂ) (h : ∀ s, ‖g s‖ ≤ ‖s‖) :
    Envelope (fun s => (N : ℂ)^(g s)) := by
  have hn := Nat.pos_of_ne_zero (NeZero.ne N)
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast Nat.one_le_of_lt hn)
  refine ⟨Real.log N, hl, fun n s hs => ?_⟩
  rw [Complex.norm_natCast_cpow_of_pos hn, Real.rpow_def_of_pos (Nat.cast_pos.mpr hn)]
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (((Complex.re_le_norm _).trans (h s)).trans
    (hs.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) n))) hl

theorem residues (Φ : ZMod N → ℂ) : Envelope (ZMod.completedLFunction₀ Φ) := by
  have hu := conductor N (fun s => -s) (fun s => (norm_neg s).le)
  have he := sum Finset.univ
    (fun j : ZMod N => fun s => Φ j * completedHurwitzZetaEven₀ (ZMod.toAddCircle j) s)
    (fun j => (const (Φ j)).mul (Kernel.hurwitzEven _))
  have ho := sum Finset.univ
    (fun j : ZMod N => fun s => Φ j * completedHurwitzZetaOdd (ZMod.toAddCircle j) s)
    (fun j => (const (Φ j)).mul (Kernel.hurwitzOdd _))
  exact (hu.mul he).add (hu.mul ho)

theorem nonprincipal (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Envelope (DirichletCharacter.completedLFunction χ) := by
  have hn : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have he : DirichletCharacter.completedLFunction χ = ZMod.completedLFunction₀ χ := by
    funext s
    simp only [DirichletCharacter.completedLFunction, ZMod.completedLFunction_eq, χ.map_zero' hn,
      χ.sum_eq_zero_of_ne_one hχ, mul_zero, zero_div, sub_zero]
  rw [he]
  exact residues χ

theorem character (χ : DirichletCharacter ℂ N) : Envelope (completion χ) := by
  classical
  by_cases hχ : χ = 1
  · have he : completion χ = OverflowResidueRH.entireRiemannXi := by
      funext s
      simp only [completion, if_pos hχ]
      rfl
    rw [he]
    exact xi
  · have he : completion χ = fun s =>
        (N : ℂ)^(s/2) * DirichletCharacter.completedLFunction χ s := by
      funext s
      simp only [completion, if_neg hχ]
    rw [he]
    exact (conductor N (fun s => s/2) Kernel.half).mul (nonprincipal χ hχ)

theorem twist (d : PrimitiveDirichletFactor) (t : ℝ) :
    Envelope (WX01.twistedCompletion d t) := by
  let _ : NeZero d.modulus := d.nonzero
  exact (character d.character).translate ((t : ℂ) * Complex.I)

end Envelope

end Secondgen.Admission.OddURH.GrandReadout

end
