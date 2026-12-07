import StrongMeasuremanGlobalForcing
import StrongMeasuremanHorizonResponse

/-! # Half-line response in the native periodic trace and forcing coordinates

A coherent reference and input with bounded integer-window graph norms have
one linearized response on all positive times. Its forcing is a single
unweighted Bochner L² class; equality of traces and forces determines it.
-/

open Filter MeasureTheory Set AttackOnStokes.Bridges
open FourierTrace StokesSpectrum
open scoped ENNReal Interval

namespace StrongMeasureman.TorusHorizonResponse

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

abbrev horizon (n : ℕ) := (n : ℝ) + 1
abbrev WindowsData := (n : ℕ) → Window (horizon n)

private theorem horizon_pos (n : ℕ) : 0 < horizon n := by unfold horizon; positivity
/-- The trace is independent of the window, and the long-window forcing
restricts almost everywhere to the short-window forcing. -/
def coherent (x : WindowsData) : Prop :=
  (∀ n, (x n).fst = (x 0).fst) ∧ ∀ i j : ℕ, i ≤ j →
    ⇑(x i).snd =ᵐ[volume.restrict (GlobalForcing.window i)] ⇑(x j).snd

abbrev Coordinate := H model × GlobalForcing.HalfLine (H model)

/-- Match the trace and the normalized L² forcing on the specified interval. -/
def MatchesWindow (z : Coordinate) (n : ℕ) (y : Window (horizon n)) : Prop :=
  y.fst = z.1 ∧ ⇑z.2 =ᵐ[volume.restrict (GlobalForcing.window n)] ⇑y.snd

/-- A uniformly bounded coherent family of graph data has exactly one
half-line coordinate with the same trace and force on every window. -/
private theorem glue_coordinates {A E : Type*} [NormedAddCommGroup E]
    (a : ℕ → A) (f : ∀ n, GlobalForcing.Local E n) (trace_eq : ∀ n, a n = a 0)
    (compatible : ∀ i j : ℕ, i ≤ j → ⇑(f i) =ᵐ[volume.restrict (GlobalForcing.window i)] ⇑(f j))
    {C : ℝ} (hb : ∀ n, ‖f n‖ ≤ C) :
    ∃! z : A × GlobalForcing.HalfLine E, ‖z.2‖ ≤ C ∧ ∀ n, a n = z.1 ∧
      ⇑z.2 =ᵐ[volume.restrict (GlobalForcing.window n)] ⇑(f n) := by
  obtain ⟨F, ⟨Fb, frep⟩, unique⟩ := GlobalForcing.glue f compatible
    ((norm_nonneg _).trans (hb 0)) hb
  refine ⟨(a 0, F), ⟨Fb, fun n => ⟨trace_eq n, frep n⟩⟩, ?_⟩
  rintro ⟨b, g⟩ ⟨gb, hg⟩
  exact Prod.ext (hg 0).1.symm (unique g ⟨gb, fun n => (hg n).2⟩)

theorem glueWindows (y : WindowsData) (yc : coherent y) {C : ℝ} (hb : ∀ n, ‖(y n).snd‖ ≤ C) :
    ∃! z : Coordinate, ‖z.2‖ ≤ C ∧ ∀ n, MatchesWindow z n (y n) :=
  glue_coordinates (fun n => (y n).fst) (fun n => (y n).snd) yc.1 yc.2 hb

/-- The native inverse of the periodic linearization on a single integer window. -/
def response {ν : ℝ} (hν : 0 < ν) (u e : WindowsData) (n : ℕ) : Window (horizon n) :=
  (context (horizon_pos n) hν).inverse (u n) (e n)

theorem response_equation {ν : ℝ} (hν : 0 < ν) (u e : WindowsData) (n : ℕ) :
    (context (horizon_pos n) hν).linear (u n) (response hν u e n) = e n :=
  (inverse_laws (horizon_pos n) hν _ _).1

private theorem response_bound {ν R K : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) (u e : WindowsData)
    (ub : ∀ n, ‖u n‖ ≤ R) (eb : ∀ n, ‖e n‖ ≤ K) (n : ℕ) :
    ‖(response hν u e n).snd‖ ≤ bound ν R * K := by
  have H := uniform_inverse_bound hν hR (horizon_pos n) (u n) (ub n)
  calc
    ‖(response hν u e n).snd‖ ≤ ‖response hν u e n‖ :=
      WithLp.norm_snd_le (p := 2) (α := _) (β := _) (x := _)
    _ ≤ ‖(context (horizon_pos n) hν).inverse (u n)‖ * ‖e n‖ :=
      ((context (horizon_pos n) hν).inverse (u n)).le_opNorm _
    _ ≤ _ := mul_le_mul H (eb n) (norm_nonneg _) ((norm_nonneg _).trans H)

/-- A collection of actual finite-window inverse responses having compatible trace
and forcing has a single half-line representative with the uniform inverse bound. -/
theorem solve_halfLine_of_coherent {ν R K : ℝ} (hν : 0 < ν) (hR : 0 ≤ R) (u e : WindowsData)
    (hy : coherent (response hν u e)) (ub : ∀ n, ‖u n‖ ≤ R) (eb : ∀ n, ‖e n‖ ≤ K) :
    ∃! z : Coordinate, ‖z.2‖ ≤ bound ν R * K ∧
      ∀ n, MatchesWindow z n (response hν u e n) :=
  glueWindows _ hy (response_bound hν hR u e ub eb)

#print axioms glueWindows
#print axioms response_equation
#print axioms solve_halfLine_of_coherent
end
end StrongMeasureman.TorusHorizonResponse
