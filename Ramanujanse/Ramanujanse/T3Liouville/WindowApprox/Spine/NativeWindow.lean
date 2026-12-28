import Ramanujanse.T3Liouville.WindowApprox.Spine.Transport
import Ramanujanse.T3Liouville.WindowApprox.Spine.Fourier
import Ramanujanse.T3Liouville.WindowApprox.Spine.Orbit

/-! Specialization to the very same coefficient operator and cost as in r2. -/
noncomputable section
set_option autoImplicit false
open SingularClosure MethbokeAddon.EhrenfestObstruction
namespace T3Liouville.WA

theorem lie_native {ν : ℝ} {n : ℕ} {F : Axis → Poly Axis}
    (hF : ∀ x : FourierCoeff, ∀ i, (F i).eval (readAxis x) = fieldAxis ν n x i)
    (p : Poly Axis) (x : FourierCoeff) :
    (lie F p).eval (readAxis x) = (native ν).L n p x :=
  (eval_lie F p (readAxis x)).trans
    (congrArg (fun v => p.diff (readAxis x) v) (funext (hF x)))

/-- At each cutoff, one polynomial works for all initial data in the ball.
The error at zero is exactly zero. No division by the initial rate occurs. -/
theorem native_window (ν : ℝ) (hν : 0 < ν) : WindowApprox ν hν := by
  intro n R hR T hT ε hε
  let A := max R 1
  have hA : 1 ≤ A := le_max_right _ _
  have hRA : R ≤ A := le_max_left _ _
  have hν3 : 0 < ν ^ 3 := pow_pos hν 3
  let δ := min ε (ε / ν ^ 3)
  have hδ : 0 < δ := lt_min hε (div_pos hε hν3)
  have hδε : δ ≤ ε := min_le_left _ _
  have hδν : δ * ν ^ 3 ≤ ε := (le_div_iff₀ hν3).mp (min_le_right _ _)
  obtain ⟨F, q, K, hK, hf, hd, hm, hq, hfield, hrate⟩ := fourier ν n A
  obtain ⟨p, hp, hall⟩ := polynomial_window hA hK hf hd hm hq hT hδ
  refine ⟨p, hp, ?_⟩
  intro b hb
  have hb' : (native ν).ball0 n A (state ν hν b n 0) :=
    ⟨hb.1, hb.2.trans (pow_le_pow_left₀ hR.le hRA 2)⟩
  obtain ⟨g, hx, hc, hu⟩ := orbit ν hν n hA hfield hrate b hb'
  obtain ⟨hv, hl⟩ := hall g
  rw [hx, hc, paid_zero, sub_zero] at hv
  simp only [hx, lie_native hfield, hrate] at hl
  constructor
  · have hu1 : g.u ^ 4 ≤ 1 := by
      simpa only [one_pow] using pow_le_pow_left₀ g.u0 g.u1 4
    exact hv.trans ((mul_le_of_le_one_right hδ.le hu1).trans hδε)
  · apply hl.trans
    calc
      δ * g.u ^ 4 ≤ δ * (ν ^ 3 * (native ν).rate ν n (state ν hν b n 0)) :=
        mul_le_mul_of_nonneg_left hu hδ.le
      _ = δ * ν ^ 3 * (native ν).rate ν n (state ν hν b n 0) := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hδν ((native ν).rate_nonneg hν n _)

end T3Liouville.WA
end
