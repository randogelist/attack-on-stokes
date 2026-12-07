import Spine.Bridges.M4_2
import Spine.Bridges.GraphFourierOrbits
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Tactic.FunProp

namespace AttackOnStokes.Bridges.GraphTranslation

open Filter Set
open scoped Topology ContDiff
variable {P A X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- At one native graph hit, commute physical translations through the
heat and quadratic maps, and invert locally on the original trajectory.
The orbit of the solution acquires every differentiability order present
in the data orbit. -/
theorem orbitRegularity (Q : X →L[ℝ] X →L[ℝ] X) (heat : A →L[ℝ] X)
    (u : X) (a : A) (hit : u - Q u u = heat a) (L : X ≃L[ℝ] X)
    (differential : ∀ v, L v = M4_2.differential Q u v)
    (τX : P → X → X) (τA : P → A → A)
    (start : τX 0 u = u) (initial : τA 0 a = a)
    (cont : ContinuousAt (fun h => τX h u) 0)
    (equivGraph : ∀ h, τX h u - Q (τX h u) (τX h u) = τX h (u-Q u u))
    (equivHeat : ∀ h, τX h (heat a) = heat (τA h a))
    (n : ℕ∞) (smooth : ContDiffAt ℝ n (fun h => τA h a) 0) :
    ContDiffAt ℝ n (fun h => τX h u) 0 := by
  let G := fun v : X => v-Q v v
  have sm : ContDiffAt ℝ ∞ G u := by dsimp [G]; fun_prop
  have d := hasFDerivAt_id (𝕜 := ℝ) u
  have der : HasFDerivAt G (L : X →L[ℝ] X) u := by
    convert d.sub (Q.hasFDerivAt_of_bilinear d d) using 1 <;> first | rfl | (ext v; exact differential v)
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  let g := sm.localInverse der hn
  have sg : ContDiffAt ℝ ∞ g (G u) := sm.to_localInverse der hn
  have tl : Tendsto (fun h => τX h u) (𝓝 0) (𝓝 u) := by simpa only [start] using cont.tendsto
  have eq : (fun h => g (heat (τA h a))) =ᶠ[𝓝 0] fun h => τX h u := by
    have leq := (sm.hasStrictFDerivAt' der hn).eventually_left_inverse
    filter_upwards [tl.eventually leq] with h hh
    change g (G (τX h u)) = τX h u at hh
    rwa [show G (τX h u) = heat (τA h a) by simp only [G,equivGraph,hit,equivHeat]] at hh
  have h0 : heat (τA 0 a) = G u := by rw [initial,← hit]
  have sg' : ContDiffAt ℝ n g (heat (τA 0 a)) := h0.symm ▸ sg.of_le (WithTop.coe_le_coe.mpr le_top)
  exact (sg'.comp 0 (heat.contDiff.contDiffAt.comp 0 smooth)).congr_of_eventuallyEq eq.symm

open MeasureTheory
variable {Ω K : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup K] [NormedSpace ℂ K]

/-- At a graph hit with smooth data translations, every calibrated
Fourier coordinate of the trajectory gains the corresponding Sobolev
order. The coordinate may be the trace, the time derivative, or the
spatial energy in the physical time-frequency product measure. -/
theorem graphSobolevLift {d : ℕ} (Q : X →L[ℝ] X →L[ℝ] X) (heat : A →L[ℝ] X)
    (u : X) (a : A) (hit : u-Q u u = heat a) (L : X ≃L[ℝ] X)
    (linear : ∀ v, L v = M4_2.differential Q u v)
    (τX : Fin d → ℝ → X → X) (τA : Fin d → ℝ → A → A)
    (originX : ∀ i, τX i 0 u = u) (originA : ∀ i, τA i 0 a = a)
    (cont : ∀ i, ContinuousAt (fun h => τX i h u) 0)
    (commuteG : ∀ i h, τX i h u - Q (τX i h u) (τX i h u) = τX i h (u-Q u u))
    (commuteE : ∀ i h, τX i h (heat a) = heat (τA i h a))
    (m : ℕ) (smooth : ∀ i, ContDiffAt ℝ m (fun h => τA i h a) 0)
    (C : X →L[ℝ] Lp K 2 μ) (k : Fin d → Ω → ℂ) (meas : ∀ i, Measurable (k i))
    (phase : ∀ i h, ⇑(C (τX i h u)) =ᵐ[μ] fun ξ => Complex.exp ((h : ℂ)*k i ξ) • C u ξ) :
    MemLp (fun ξ => (Real.sqrt (∑ i, ‖k i ξ‖^2))^m • C u ξ) 2 μ := by
  apply GraphFourierOrbits.radialFrequencyMoment k _ m meas (Lp.memLp (C u))
  intro i
  have sm := orbitRegularity Q heat u a hit L linear (τX i) (τA i) (originX i) (originA i)
    (cont i) (commuteG i) (commuteE i) m (smooth i)
  apply GraphFourierOrbits.frequencyMoments (fun h => C (τX i h u)) _ _ m (phase i)
  exact C.contDiff.contDiffAt.comp 0 sm

end AttackOnStokes.Bridges.GraphTranslation
