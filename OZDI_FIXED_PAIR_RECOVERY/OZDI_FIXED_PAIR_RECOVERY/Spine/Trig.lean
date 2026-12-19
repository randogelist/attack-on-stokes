import OZDI_FIXED_PAIR_RECOVERY.Spine.Transport
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! Transport of the power series factors in the cleared trigonometric
identity. Only finite derivative relations are passed through σ. -/

noncomputable section

namespace OZDI.FixedPair

private theorem fixed_trig_derivatives (σ : ℂ ≃+* ℂ) (n : ℕ) :
    σ (iteratedDeriv n Complex.sin 0) = iteratedDeriv n Complex.sin 0 ∧
    σ (iteratedDeriv n Complex.cos 0) = iteratedDeriv n Complex.cos 0 := by
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    constructor
    · rw [iteratedDeriv_succ', Complex.deriv_sin]
      exact ih.2
    · rw [iteratedDeriv_succ', Complex.deriv_cos', iteratedDeriv_fun_neg,
        map_neg, ih.1]

private theorem transports_linear_argument (σ : ℂ ≃+* ℂ) (l : ℂ) (f : ℂ → ℂ)
    (ha : ∀ z, AnalyticAt ℂ f z)
    (hd : ∀ n : ℕ, ContDiff ℂ n f)
    (hfix : ∀ n : ℕ, σ (iteratedDeriv n f 0) = iteratedDeriv n f 0) :
    Transports σ (fun z => f (z / 2 * l)) (fun z => f (z / 2 * σ l)) := by
  have hlin (d : ℂ) :
      (fun z : ℂ => f (z / 2 * d)) = (fun z => f (d / 2 * z)) := by
    funext z
    exact congrArg f (by ring)
  have han (c : ℂ) : AnalyticAt ℂ (fun z : ℂ => f (c * z)) 0 := by
    have hg : AnalyticAt ℂ (fun z : ℂ => c * z) 0 :=
      (analyticAt_const (v := c)).mul analyticAt_id
    exact (ha (c * 0)).comp hg
  rw [hlin l, hlin (σ l)]
  refine ⟨han _, han _, ?_⟩
  intro n
  simp [iteratedDeriv_comp_const_mul (hd n), hfix n, map_ofNat]

theorem transports_cos (σ : ℂ ≃+* ℂ) (l : ℂ) :
    Transports σ (fun z => Complex.cos (z / 2 * l))
      (fun z => Complex.cos (z / 2 * σ l)) :=
  transports_linear_argument σ l Complex.cos (fun _ => Complex.analyticAt_cos)
    (fun _ => Complex.contDiff_cos) (fun n => (fixed_trig_derivatives σ n).2)

theorem transports_sin (σ : ℂ ≃+* ℂ) (l : ℂ) :
    Transports σ (fun z => Complex.sin (z / 2 * l))
      (fun z => Complex.sin (z / 2 * σ l)) :=
  transports_linear_argument σ l Complex.sin (fun _ => Complex.analyticAt_sin)
    (fun _ => Complex.contDiff_sin) (fun n => (fixed_trig_derivatives σ n).1)

theorem transports_half_mul (σ : ℂ ≃+* ℂ) (l : ℂ) :
    Transports σ (fun z => l * (z / 2)) (fun z => σ l * (z / 2)) := by
  have hlin (c : ℂ) :
      (fun z : ℂ => c * (z / 2)) = (fun z => id (z / 2 * c)) := by
    funext z
    exact mul_comm _ _
  rw [hlin l, hlin (σ l)]
  refine transports_linear_argument σ l id (fun _ => analyticAt_id)
    (fun _ => contDiff_id) ?_
  intro n
  rw [iteratedDeriv_id]
  split_ifs <;> simp

end OZDI.FixedPair
