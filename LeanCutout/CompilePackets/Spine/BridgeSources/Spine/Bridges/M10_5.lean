import Spine.Bridges.ClockMoments
import Spine.Bridges.ClockHerglotz
import Spine.Bridges.M9_7
import Spine.Bridges.M10_4

/-! # M10.5 · FORCED_FDSN_TERMINAL_HERGLOTZ_INVARIANCE

Scope. A seed and its prefix perturbation have identical velocity and force on [s,T), where
0≤s<T<∞. Use the same ν, native operator J, clock origin s and complexification of H.

Registered identity. Identical restarted tails imply Πₛᵘ=Πₛᵘʰ. For divergent action on 0≤s<T<∞,
limₘ(∫tᵐ dTr Πₛ)^{1/m}=T.

Proof status in the dossier. Derived on the registered inputs. Periodic tail equality has native
source. The transformed scalar kernel, the operator-valued measure and the terminal lower bound
use the indicated changes of variable and M10.4. Earlier restarts require their own tail
equality.

Dossier: endpoints/subspines/M10.5.md
-/

namespace AttackOnStokes.Bridges.M10_5

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (X M H : Type*) where
  start : ℝ
  terminal : ℝ
  tail : X → X
  mass : X → M
  transform : M → ℂ → H
  moment : M → ℕ → ℝ
  divergent : X → Prop

variable {X M H : Type*} (ctx : Context X M H)

/-- A perturbation ending before restart s preserves the entire restarted measure. Inputs:
localizedPairVelocity_eq_seed_off_support, localizedPairForceCorrection_tsupport_subset. -/
def step1 : Prop :=
  ∀ u v, ctx.tail u = ctx.tail v → ctx.mass u = ctx.mass v

/-- The common measure has the same operator Herglotz transform and moments. Inputs: S1,
resolvent_eq_integral_positiveKernel, analyticAt_resolvent. -/
def step2 : Prop :=
  ∀ u v, ctx.tail u = ctx.tail v → (∀ z, ctx.transform (ctx.mass u) z = ctx.transform (ctx.mass v)
    z) ∧ ∀ m, ctx.moment (ctx.mass u) m = ctx.moment (ctx.mass v) m

/-- Divergent action at a finite T is visible in the scalar moment roots. Inputs: transform_zero. -/
def step3 : Prop :=
  ∀ u, 0 ≤ ctx.start → ctx.start < ctx.terminal → ctx.divergent u → Filter.Tendsto (fun m : ℕ =>
    (ctx.moment (ctx.mass u) m) ^ ((m : ℝ)⁻¹)) Filter.atTop (nhds ctx.terminal)

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx

end

end AttackOnStokes.Bridges.M10_5

namespace AttackOnStokes.Bridges.M10_5

open Set Filter MeasureTheory InnerProductSpace
open scoped ENNReal Interval Topology InnerProductSpace
noncomputable section

variable {V F H K : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def tailFields (s T : ℝ) (u : ℝ → V × F) := (Ico s T).indicator u

omit [NormedSpace ℝ V] [NormedSpace ℝ F] in
private theorem tailFields_twice (s T : ℝ) (u : ℝ → V × F) :
    tailFields s T (tailFields s T u) = tailFields s T u := by
  funext t
  by_cases h : t ∈ Ico s T <;> simp [tailFields,h]

def physicalRate (p : M10_1.EnergyPivot V F H) (ν : ℝ) (u : ℝ → V × F) (t : ℝ) :=
  max (M10_1.directionalRate p ν (u t).1) 0

/-- A seed keeps its full velocity and force. Its regularity records the
registered M10.4 inputs on the common restarted interval. -/
@[ext] structure Trajectory (p : M10_1.EnergyPivot V F H) (ν s T : ℝ) where
  fields : ℝ → V × F
  velocityMeas : StronglyMeasurable (fun t => p.embed ((tailFields s T fields t).1))
  rateMeas : Measurable (physicalRate p ν (tailFields s T fields))
  prefixIntegrable : ∀ t ∈ Ico s T, IntervalIntegrable (physicalRate p ν (tailFields s T fields)) volume s t

variable (p : M10_1.EnergyPivot V F H) {ν s T : ℝ}

def restart (u : Trajectory p ν s T) : Trajectory p ν s T where
  fields := tailFields s T u.fields
  velocityMeas := by simpa only [tailFields_twice] using u.velocityMeas
  rateMeas := by simpa only [tailFields_twice] using u.rateMeas
  prefixIntegrable := by simpa only [tailFields_twice] using u.prefixIntegrable

omit [CompleteSpace H] in
/-- Equality is tested only on the common half-open lifetime. -/
theorem matchRestart (u v : Trajectory p ν s T) (h : EqOn u.fields v.fields (Ico s T)) :
    restart p u = restart p v := by
  apply Trajectory.ext
  funext t
  by_cases ht : t ∈ Ico s T
  · exact (indicator_of_mem ht _).trans ((h ht).trans (indicator_of_mem ht _).symm)
  · exact (indicator_of_notMem ht _).trans (indicator_of_notMem ht _).symm

/-- Alongside the real operator measure, retain its complexified density
for Bochner integration and its scalar trace density for moments. -/
structure Mass (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] where
  realMass : Set ℝ → H →L[ℝ] H
  complexDensity : ℝ → K →L[ℂ] K
  traceDensity : ℝ → ℝ

variable (ι : H →ₗᵢ[ℝ] K)

def makeMass (fields : ℝ → V × F) (ν s T : ℝ) : Mass H K :=
  let v := fun t => p.embed (fields t).1
  let w := M10_4.clockDensity (physicalRate p ν fields) s
  ⟨ClockTrace.operatorMass v w (volume.restrict (Ico s T)),
    ClockHerglotz.density (fun t => ι (v t)) w,w⟩

def nativeContext (ν s T : ℝ) : Context (Trajectory p ν s T) (Mass H K) (K →L[ℂ] K) where
  start := s
  terminal := T
  tail := restart p
  mass u := makeMass p ι (restart p u).fields ν s T
  transform a := ClockHerglotz.transform a.complexDensity (volume.restrict (Ico s T))
  moment a := ClockMoments.moment a.traceDensity s T
  divergent u := (∫⁻ t in Ico s T, ENNReal.ofReal (physicalRate p ν (restart p u).fields t)) = ⊤

omit [CompleteSpace H] [CompleteSpace K] in
/-- Transfer the rank-one operator to the fixed complexification on the
embedded real subspace. The real and complex readouts therefore use the
same projection and the same clock density. -/
theorem complexDensity_on_real (innerMap : ∀ x y, ⟪ι x,ι y⟫_ℂ = (⟪x,y⟫_ℝ : ℂ))
    (v : ℝ → H) (w : ℝ → ℝ) (t : ℝ) (y : H) :
    ClockHerglotz.density (fun t => ι (v t)) w t (ι y) =
      ι (ClockTrace.density v w t y) := by
  have he : ClockHerglotz.direction (ι (v t)) = ι (ClockTrace.direction (v t)) := by
    change ((‖ι (v t)‖⁻¹ : ℝ) : ℂ) • ι (v t) = ι (‖v t‖⁻¹ • v t)
    rw [ι.norm_map,Complex.coe_smul,map_smul]
  simp only [ClockHerglotz.density,ClockHerglotz.projection,ClockTrace.density,ClockTrace.projector,
    smul_apply,rankOne_apply,he,innerMap,map_smul,Complex.coe_smul]

theorem matchedTerminalHerglotz (ν s T : ℝ) (hsT : s < T) :
    let c := nativeContext p ι ν s T
    conclusion c ∧
      (∀ u z, 0 < z.im → DifferentiableAt ℂ (c.transform (c.mass u)) z ∧
        ∀ x : K, 0 ≤ (⟪x,c.transform (c.mass u) z x⟫_ℂ).im) ∧
      (∀ u, c.divergent u → IsGreatest (ClockMoments.traceMeasure s T (c.mass u).traceDensity).support T) ∧
      (∀ u (I : Type*) [Countable I] (b : HilbertBasis I ℝ H) (B : Set ℝ),
        HasSum (fun i => ⟪b i,(c.mass u).realMass B (b i)⟫_ℝ)
          (∫ t in B,(c.mass u).traceDensity t ∂volume.restrict (Ico s T))) := by
  let c := nativeContext p ι ν s T
  let fields := fun u : Trajectory p ν s T => (restart p u).fields
  let ρ := fun u => physicalRate p ν (fields u)
  let w := fun u => M10_4.clockDensity (ρ u) s
  let v := fun u t => p.embed (fields u t).1
  have nn u t : 0 ≤ ρ u t := le_max_right _ _
  have nw u t : 0 ≤ w u t := mul_nonneg (Real.exp_pos _).le (nn u t)
  have mass u := M10_4.terminalClockMass hsT (ρ u) (nn u) u.prefixIntegrable u.rateMeas.aestronglyMeasurable
  have tail u (hd : c.divergent u) (b : ℝ) (hb : b ∈ Ioo s T) : 0 < ∫ t in Ico b T, w u t := by
    rw [show (∫ t in Ico b T, w u t) = _ from ClockMoments.terminalTail hsT (nn u)
      u.prefixIntegrable u.rateMeas.aestronglyMeasurable hd b ⟨hb.1.le,hb.2⟩]
    exact Real.exp_pos _
  have equalMass : step1 c := fun u v h => congrArg (fun x : Trajectory p ν s T => makeMass p ι x.fields ν s T) h
  refine ⟨⟨equalMass,?_,?_⟩,?_,?_,?_⟩
  · intro u v h
    rw [equalMass u v h]
    exact ⟨fun _ => rfl,fun _ => rfl⟩
  · intro u hs _ hd
    exact ClockMoments.momentRoot hs hsT (nw u) (mass u).1 ((mass u).2.2.mpr hd) (tail u hd)
  · intro u z hz
    have hu := ι.continuous.comp_stronglyMeasurable u.velocityMeas
    exact ⟨(ClockHerglotz.transform_deriv (ClockHerglotz.integrableDensity (mass u).1 hu) hz).differentiableAt,
      ClockHerglotz.quadratic_im_nonneg (mass u).1 (nw u) hu hz⟩
  · intro u hd
    exact ClockMoments.terminalSupport hsT (nw u) (mass u).1 (tail u hd)
  · intro u I _ b B
    apply ClockTrace.mass_hasTrace b u.velocityMeas (mass u).1 (nw u) _ B
    intro t ht
    have hx : (fields u t).1 = 0 := p.injective (ht.trans (map_zero p.embed).symm)
    change M10_3.clock (ρ u) s t * max (M10_1.directionalRate p ν (fields u t).1) 0 = 0
    simp [hx,M10_1.directionalRate]

end
end AttackOnStokes.Bridges.M10_5

#print axioms AttackOnStokes.Bridges.M10_5.matchedTerminalHerglotz
#print axioms AttackOnStokes.Bridges.M10_5.complexDensity_on_real
