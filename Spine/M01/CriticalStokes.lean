import GGH
import Spine.M01.AddSub

/-!
P00C/P01C — abstract critical Stokes-graph and Hilbert-Duhamel contracts.
The spaces, maps, normalization, and orthogonality hypotheses MUST be
realized by the actual Sobolev/Stokes theory. This file is not that realization.
B-Tier source; elaboration and Netcup audit pending.
-/

namespace AttackOnStokes

open scoped InnerProductSpace

noncomputable section

private theorem stokesAddSub (V : Type*) [AddCommGroup V] : AddSubLaws V where
  assoc := AddSemigroup.add_assoc
  comm := AddCommMagma.add_comm
  addZero := AddZeroClass.add_zero
  negAdd := AddGroup.neg_add_cancel
  subNeg := SubNegMonoid.sub_eq_add_neg

variable {A X Y : Type*}
variable [NormedAddCommGroup A] [InnerProductSpace ℝ A] [CompleteSpace A]
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- A calibrated realization must identify Y with the viscosity-weighted
initial/forcing Hilbert sum and stokes with the physical Stokes graph. -/
structure CriticalStokesData (A X Y : Type*)
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  stokes : X ≃L[ℝ] Y
  stokes_norm : ∀ u, ‖stokes u‖ = ‖u‖
  heat : A →L[ℝ] X
  trace : X →L[ℝ] A
  trace_heat : ∀ a, trace (heat a) = a
  heat_norm : ∀ a, ‖heat a‖ = ‖a‖
  heat_orthogonal : ∀ a w, trace w = 0 → ⟪heat a, w⟫_ℝ = 0
  circle : X →L[ℝ] (X →L[ℝ] X)
  circle_symm : ∀ u v, circle u v = circle v u
  circle_trace : ∀ u v, trace (circle u v) = 0

/-- The heat/zero-trace splitting is an actual decomposition, not an
assumption of ordinary-NSE existence. -/
theorem criticalHeat_zeroTrace_split (D : CriticalStokesData A X Y) (u : X) :
    ∃! w : X, D.trace w = 0 ∧ u = D.heat (D.trace u) + w := by
  refine ⟨u - D.heat (D.trace u), ?_, ?_⟩
  · constructor
    · rw [map_sub, D.trace_heat, (stokesAddSub A).subtract_self]
    · exact (stokesAddSub X).split u _
  · intro w hw
    calc
      w = (D.heat (D.trace u) + w) - D.heat (D.trace u) := (stokesAddSub X).recover _ _
      _ = u - D.heat (D.trace u) := by rw [← hw.2]

/-- Orthogonality gives the exact energy splitting. -/
theorem criticalHeat_normSq_split (D : CriticalStokesData A X Y) (u : X) :
    ‖u‖ ^ 2 = ‖D.trace u‖ ^ 2 +
      ‖u - D.heat (D.trace u)‖ ^ 2 := by
  let w := u - D.heat (D.trace u)
  have hw : D.trace w = 0 := by
    dsimp [w]
    rw [map_sub, D.trace_heat, (stokesAddSub A).subtract_self]
  have hu : u = D.heat (D.trace u) + w := (stokesAddSub X).split u _
  change ‖u‖ ^ 2 = ‖D.trace u‖ ^ 2 + ‖w‖ ^ 2
  calc
    ‖u‖ ^ 2 = ‖D.heat (D.trace u) + w‖ ^ 2 := congrArg (fun x : X => ‖x‖ ^ 2) hu
    _ = ‖D.trace u‖ ^ 2 + ‖w‖ ^ 2 := by
      rw [norm_add_sq_real, D.heat_norm, D.heat_orthogonal _ _ hw, MulZeroClass.mul_zero, AddZeroClass.add_zero]

/- The algebraic quadratic graph needs only a real normed vector space.
   Keep the earlier critical Hilbert splitting contract unchanged. -/
section Duhamel

variable {Z : Type*}
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- This coordinate graph is equivalent to the native graph only after
the critical Stokes/Duhamel calibration has been proved. -/
def criticalDuhamelGraph (Q : Z →L[ℝ] (Z →L[ℝ] Z)) (u : Z) : Z :=
  u - Q u u

/-- Exact quadratic remainder, with no PDE or regularity premise. -/
theorem criticalDuhamelGraph_add (Q : Z →L[ℝ] (Z →L[ℝ] Z)) (v h : Z) :
    criticalDuhamelGraph Q (v + h) =
      criticalDuhamelGraph Q v +
        (h - (Q v h + Q h v)) - Q h h := by
  unfold criticalDuhamelGraph
  rw [map_add Q, ContinuousLinearMap.add_apply, map_add (Q v), map_add (Q h)]
  exact (stokesAddSub Z).quadratic_remainder _ _ _ _ _ _

end Duhamel

end
end AttackOnStokes
