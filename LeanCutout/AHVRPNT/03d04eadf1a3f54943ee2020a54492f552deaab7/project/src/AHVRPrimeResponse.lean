import AHVRPrimeSpectralResponse
import AHVRWitness

namespace AHVR.PrimeReconstruction

variable {q : ℕ} [NeZero q]

theorem exactResponse_continuous (χ : DirichletCharacter ℂ q) {X : ℕ} (hX : 2 ≤ X) :
    Continuous (exactResponse χ X) := by
  have hp : Continuous (responsePoint X) := by
    change Continuous (fun t : ℝ => Complex.mk (1 / 2 + width X) t)
    simp only [Complex.mk_eq_add_mul_I]
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hd := Character.completion_differentiable χ
  have hn (t : ℝ) : Character.completion χ (responsePoint X t) ≠ 0 := by
    apply Character.completion_ne_zero_right
    change (1 / 2 : ℝ) < 1 / 2 + width X
    linarith [width_pos hX]
  have hquot : Continuous (fun t : ℝ => deriv (Character.completion χ) (responsePoint X t) /
      Character.completion χ (responsePoint X t)) :=
    (hd.deriv.continuous.comp hp).div (hd.continuous.comp hp) hn
  exact Complex.continuous_re.comp hquot

end AHVR.PrimeReconstruction
