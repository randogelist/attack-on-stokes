import MMSMPhysical.CXCore.Spine.Restart
import MMSMPhysical.Spine.Graph
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local restart from a quadratic mild equation

The local solver acts on the closed ball of radius twice the norm of the
heat evolution. Only solutions in this ball need a physical readout.
-/

noncomputable section
open BTierLeanTreeMirror MMSMQuantumExclusion Set
open scoped ENNReal NNReal
set_option autoImplicit false

namespace MMSMPhysical.CXCore

/-- Banach iteration in the original window space. The proof includes
zero heat input and allows a nonsymmetric bilinear response. -/
theorem small_mild_solution {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (y : X) (Q : X →L[ℝ] X →L[ℝ] X)
    (hsmall : 4 * ‖Q‖ * ‖y‖ < 1) :
    ∃ x : X, ‖x‖ ≤ 2 * ‖y‖ ∧ x = y + Q x x := by
  let D : Set X := {x | ‖x‖ ≤ 2 * ‖y‖}
  let f : X → X := fun x => y + Q x x
  have hclosed : IsClosed D := isClosed_le continuous_norm continuous_const
  have hzero : (0 : X) ∈ D := by
    change ‖(0 : X)‖ ≤ 2 * ‖y‖
    rw [norm_zero]
    positivity
  have hmap : MapsTo f D D := by
    intro x hx
    change ‖x‖ ≤ 2 * ‖y‖ at hx
    change ‖y + Q x x‖ ≤ 2 * ‖y‖
    have hq : ‖Q x x‖ ≤ ‖y‖ := by
      calc
        ‖Q x x‖ ≤ ‖Q‖ * (2 * ‖y‖) * (2 * ‖y‖) :=
          Q.le_of_opNorm₂_le_of_le (x := x) (y := x) le_rfl hx hx
        _ = 4 * ‖Q‖ * ‖y‖ * ‖y‖ := by ring
        _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hsmall.le (norm_nonneg y)
        _ = ‖y‖ := one_mul _
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hq)
  have hdist (x z : X) (hx : x ∈ D) (hz : z ∈ D) :
      dist (f x) (f z) ≤ 4 * ‖Q‖ * ‖y‖ * dist x z := by
    change ‖x‖ ≤ 2 * ‖y‖ at hx
    change ‖z‖ ≤ 2 * ‖y‖ at hz
    have hd : f x - f z = Q (x - z) x + Q z (x - z) := by
      simp only [f, map_sub, sub_apply]
      abel
    rw [dist_eq_norm, dist_eq_norm, hd]
    calc
      ‖Q (x - z) x + Q z (x - z)‖ ≤ ‖Q (x - z) x‖ + ‖Q z (x - z)‖ :=
        norm_add_le _ _
      _ ≤ ‖Q‖ * ‖x - z‖ * (2 * ‖y‖) + ‖Q‖ * (2 * ‖y‖) * ‖x - z‖ :=
        add_le_add (Q.le_of_opNorm₂_le_of_le (x := x - z) (y := x) le_rfl le_rfl hx)
          (Q.le_of_opNorm₂_le_of_le (x := z) (y := x - z) le_rfl hz le_rfl)
      _ = 4 * ‖Q‖ * ‖y‖ * ‖x - z‖ := by ring
  let k : ℝ≥0 := ⟨4 * ‖Q‖ * ‖y‖, by positivity⟩
  have hf : ContractingWith k (hmap.restrict f D D) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x z => ?_⟩
    · exact hsmall
    · exact hdist x.val z.val x.property z.property
  obtain ⟨x, hx, hfix, _⟩ :=
    ContractingWith.exists_fixedPoint' hclosed.isComplete hmap hf hzero (edist_ne_top _ _)
  exact ⟨x, hx, hfix.eq.symm⟩

variable {i : MMSM.Case} {ν : MMSM.RealViscosity}

/-- Local analytic data. At time s the heat input is formed from the
current physical velocity. The extension implication is required only for
a fixed point of the local equation inside its specified ball. -/
structure Mild (F : Flow i ν) where
  K : ℝ
  positive : 0 < K
  B : ℝ → WindowSpace
  heat : ∀ δ : ℝ, SpaceField i → (B δ).X
  Q : ∀ δ : ℝ, (B δ).X →L[ℝ] (B δ).X →L[ℝ] (B δ).X
  response : ∀ δ, 0 < δ → ‖Q δ‖ ^ 4 ≤ K * δ
  heat_bound : ∀ (a : Data i) (s δ : ℝ), 0 ≤ s → ENNReal.ofReal s < F.lifetime a →
    0 < δ → ENNReal.ofReal (‖heat δ (F.velocity a s)‖ ^ 4) ≤ F.evolution.criticalNorm a s ^ 4
  extend : ∀ (a : Data i) (s δ : ℝ), 0 ≤ s → ENNReal.ofReal s < F.lifetime a →
    0 < δ → ∀ x : (B δ).X, ‖x‖ ≤ 2 * ‖heat δ (F.velocity a s)‖ →
    x = heat δ (F.velocity a s) + Q δ x x →
    ∃ (u : ℝ → SpaceField i) (p : ℝ → ScalarField i), Solves i ν a u p (s + δ)

/-- Use the fourth powers directly. K absorbs the factor ν⁻³. -/
theorem Mild.small {F : Flow i ν} (M : Mild F) (a : Data i) (s δ : ℝ)
    (hs : 0 ≤ s) (hpre : ENNReal.ofReal s < F.lifetime a) (hδ : 0 < δ)
    (hsmall : F.evolution.criticalNorm a s ^ 4 <
      ENNReal.ofReal ((1 / (256 * M.K)) / δ)) :
    4 * ‖M.Q δ‖ * ‖M.heat δ (F.velocity a s)‖ < 1 := by
  let z := ‖M.heat δ (F.velocity a s)‖
  have hk := M.positive
  have hz : z ^ 4 < (1 / (256 * M.K)) / δ :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (pow_nonneg (norm_nonneg _) 4)).mp
      ((M.heat_bound a s δ hs hpre hδ).trans_lt hsmall)
  have hprod : z ^ 4 * δ * (256 * M.K) < 1 :=
    (lt_div_iff₀ (by positivity : 0 < 256 * M.K)).mp ((lt_div_iff₀ hδ).mp hz)
  have hpow : (4 * ‖M.Q δ‖ * z) ^ 4 < 1 := by
    calc
      (4 * ‖M.Q δ‖ * z) ^ 4 = ‖M.Q δ‖ ^ 4 * (256 * z ^ 4) := by ring
      _ ≤ M.K * δ * (256 * z ^ 4) :=
        mul_le_mul_of_nonneg_right (M.response δ hδ) (by positivity)
      _ = z ^ 4 * δ * (256 * M.K) := by ring
      _ < 1 := hprod
  by_contra hn
  have hle : (1 : ℝ) ^ 4 ≤ (4 * ‖M.Q δ‖ * z) ^ 4 :=
    pow_le_pow_left₀ zero_le_one (le_of_not_gt hn) 4
  rw [one_pow] at hle
  exact (not_lt_of_ge hle) hpow

private theorem solution_le {F : Flow i ν} {a : Data i} {H : ℝ} (hH : 0 < H)
    {u : ℝ → SpaceField i} {p : ℝ → ScalarField i} (hu : Solves i ν a u p H) :
    ENNReal.ofReal H ≤ F.lifetime a := by
  rcases i with ⟨d,o⟩
  cases o with
  | torus => exact (F.front a).1.maximal H u p hH hu
  | wholeSpace => exact (F.front a).1.maximal (ENNReal.ofReal H) u p hu

theorem Mild.restart {F : Flow i ν} (M : Mild F) : CriticalRestart F := by
  have hk := M.positive
  refine ⟨1 / (256 * M.K), by positivity, ?_⟩
  intro a s δ hs hpre hδ hsmall
  obtain ⟨x, hx, he⟩ := small_mild_solution (M.heat δ (F.velocity a s)) (M.Q δ)
    (M.small a s δ hs hpre hδ hsmall)
  obtain ⟨u, p, hu⟩ := M.extend a s δ hs hpre hδ x hx he
  exact solution_le (F := F) (add_pos_of_nonneg_of_pos hs hδ) hu

end MMSMPhysical.CXCore
end
