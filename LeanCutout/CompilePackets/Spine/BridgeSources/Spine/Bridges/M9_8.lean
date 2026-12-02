import Spine.Bridges.PeriodicClassical
import Mathlib.MeasureTheory.Integral.Prod
import Spine.Bridges.M9_4R

/-! # M9.8 · FDSN_TRANSVERSE_FLAT_RESIDUAL_LIFT

Scope. For a pure Euclidean lift in n=3+m, m>0, take a finite-energy R³ seed (u,p,f) and a
smooth compact transverse cutoff χ(y) equal to one on a ball. The seed force has the required
support and smoothness. The lifted force must meet the same requirements through T*.

Registered identity. F_horizontal=χf+(χ²−χ)B(u,u)−ν(Δᵧχ)u and F_vertical=p∇ᵧχ.

Proof status in the dossier. Open beyond the deductions below. TFRLₙ remains open for pure ℝⁿ,
n>3. The displayed force is smooth preterminally; no linked local declaration cancels its
terminal collar terms, constructs an admissible lift or proves the target competitor exclusion.

Dossier: endpoints/subspines/M9.8.md
-/

namespace AttackOnStokes.Bridges.M9_8

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (Y X V C : Type*) where
  nu : ℝ
  pressure : ℝ
  baseEnergy : ℝ
  cutoffSq : ℝ
  localizedEnergy : ℝ
  constantEnergy : ℝ≥0∞
  chi : Y → ℝ
  lapChi : Y → ℝ
  baseForce : X
  nonlinear : X
  velocity : X
  horizontal : Y → X
  vertical : Y → V
  gradChi : Y → V
  corePreserved : Prop
  admissibleCorrection : C → Prop
  cancelsCollar : C → Prop
  smoothTerminalForce : C → Prop
  preservesSingularCore : C → Prop
  excludesTargetCompetitors : C → Prop

variable {Y X V C : Type*} [AddCommGroup X] [Module ℝ X] [SMul ℝ V] (ctx : Context Y X V C)

/-- A nonzero constant suspension of the R³ seed to pure ℝ^(3+m), m>0, fails the energy condition.
Inputs: CandidateProperties, CompactLocalBlowup. -/
def step1 : Prop :=
  0 < ctx.baseEnergy → ctx.constantEnergy = ⊤

/-- Transverse localization repairs the energy and preserves the singular core. -/
def step2 : Prop :=
  ctx.localizedEnergy = ctx.cutoffSq * ctx.baseEnergy ∧ ctx.corePreserved

/-- The localized pressure-form residual identifies the unresolved terms exactly. Inputs: S2,
navierStokesResidual. -/
def step3 : Prop :=
  ∀ y, ctx.horizontal y = ctx.chi y • ctx.baseForce + (ctx.chi y ^ 2 - ctx.chi y) • ctx.nonlinear -
    (ctx.nu * ctx.lapChi y) • ctx.velocity ∧ ctx.vertical y = ctx.pressure • ctx.gradChi y

/-- A sufficient repair has an explicit remaining requirement. Inputs: S3. -/
def step4 : Prop :=
  ∀ h, ctx.admissibleCorrection h → ctx.cancelsCollar h → ctx.smoothTerminalForce h

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step1 ctx ∧ step2 ctx ∧ step3 ctx ∧ step4 ctx

/-- Stronger target awaiting the additional input or construction specified in the dossier. -/
def fullTarget : Prop :=
  ∃ h, ctx.admissibleCorrection h ∧ ctx.cancelsCollar h ∧ ctx.smoothTerminalForce h ∧
    ctx.preservesSingularCore h ∧ ctx.excludesTargetCompetitors h

end

noncomputable section
open Set MeasureTheory Filter PeriodicClassical
open scoped ContDiff Topology InnerProductSpace ENNReal

abbrev X := DomainSpace 2
abbrev Y (k : ℕ) := DomainSpace k
abbrev XY (k : ℕ) := X × Y k
abbrev VF (k : ℕ) := ℝ × XY k → XY k
abbrev PF (k : ℕ) := ℝ × XY k → ℝ

variable {k : ℕ}

def localized (χ : Y k → ℝ) (u : Velocity 2) : VF k :=
  fun z => (χ z.2.2 • u (z.1,z.2.1),0)

def localizedPressure (χ : Y k → ℝ) (p : Pressure 2) : PF k :=
  fun z => χ z.2.2 * p (z.1,z.2.1)

def lap {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : DomainSpace d → E) (x : DomainSpace d) : E :=
  ∑ i, fderiv ℝ (fun q => fderiv ℝ g q (coordinateVector i)) x (coordinateVector i)

def grad {d : ℕ} (g : DomainSpace d → ℝ) (x : DomainSpace d) : DomainSpace d :=
  ∑ i, fderiv ℝ g x (coordinateVector i) • coordinateVector i

/-- Component of the physical residual on the Cartesian product. Both
spatial derivative blocks, both convective velocities and both Laplacians
are included before restricting to a localized velocity. -/
def component {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : ℝ) (U : VF k) (v : ℝ × XY k → E) (t : ℝ) (x : X) (y : Y k) : E :=
  fderiv ℝ (fun r : ℝ => v (r,x,y)) t 1 +
    fderiv ℝ (fun a : X => v (t,a,y)) x (U (t,x,y)).1 +
    fderiv ℝ (fun b : Y k => v (t,x,b)) y (U (t,x,y)).2 -
    ν • (lap (fun a : X => v (t,a,y)) x + lap (fun b : Y k => v (t,x,b)) y)

def productResidual (ν : ℝ) (U : VF k) (P : PF k) : VF k :=
  fun z => (component ν U (fun q => (U q).1) z.1 z.2.1 z.2.2 +
     grad (fun x => P (z.1,x,z.2.2)) z.2.1,
    component ν U (fun q => (U q).2) z.1 z.2.1 z.2.2 +
     grad (fun y => P (z.1,z.2.1,y)) z.2.2)

private theorem partial_scaled {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : DomainSpace d → E} (hg : ContDiff ℝ ∞ g) (c : ℝ) (x v : DomainSpace d) :
    fderiv ℝ (fun a => c • g a) x v = c • fderiv ℝ g x v := by
  exact congrArg (fun F : DomainSpace d →L[ℝ] E => F v) (((hg.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv)

private theorem partial_cut {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : DomainSpace d → ℝ} (hg : ContDiff ℝ ∞ g) (c : E) (x v : DomainSpace d) :
    fderiv ℝ (fun a => g a • c) x v = fderiv ℝ g x v • c := by
  exact congrArg (fun F : DomainSpace d →L[ℝ] E => F v)
    ((hg.differentiable (by simp) x).hasFDerivAt.smul_const c).fderiv

private theorem lap_scaled {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : DomainSpace d → E} (hg : ContDiff ℝ ∞ g) (c : ℝ) (x : DomainSpace d) :
    lap (fun y => c • g y) x = c • lap g x := by
  unfold lap
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [partial_scaled hg]
  exact partial_scaled (spatial_partial_contDiff hg i) c x (coordinateVector i)

private theorem lap_cut {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : DomainSpace d → ℝ} (hg : ContDiff ℝ ∞ g) (c : E) (x : DomainSpace d) :
    lap (fun y => g y • c) x = lap g x • c := by
  unfold lap
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [partial_cut hg]
  exact partial_cut (spatial_partial_contDiff hg i) c x (coordinateVector i)

private theorem grad_scaled {d : ℕ} {g : DomainSpace d → ℝ} (hg : ContDiff ℝ ∞ g)
    (c : ℝ) (x : DomainSpace d) : grad (fun y => c * g y) x = c • grad g x := by
  unfold grad
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [←mul_smul]
  exact congrArg (fun a : ℝ => a • coordinateVector i) (partial_scaled hg c x (coordinateVector i))

theorem cutoff_residual {ν t : ℝ} {u f : Velocity 2} {p : Pressure 2} {χ : Y k → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hu : ContDiff ℝ ∞ (fun x => u (t,x)))
    (hp : ContDiff ℝ ∞ (fun x => p (t,x))) (x : X)
    (ht : DifferentiableAt ℝ (fun r : ℝ => u (r,x)) t)
    (heq : navierStokesResidual ν u p t x = f (t,x)) (y : Y k) :
    productResidual ν (localized χ u) (localizedPressure χ p) (t,x,y) =
      (χ y • f (t,x) + ((χ y)^2 - χ y) • advection u t x -
        (ν * lap χ y) • u (t,x), p (t,x) • grad χ y) := by
  apply Prod.ext
  · change fderiv ℝ (fun r : ℝ => χ y • u (r,x)) t 1 +
        fderiv ℝ (fun a : X => χ y • u (t,a)) x (χ y • u (t,x)) +
        fderiv ℝ (fun b : Y k => χ b • u (t,x)) y 0 -
        ν • (lap (fun a : X => χ y • u (t,a)) x + lap (fun b : Y k => χ b • u (t,x)) y) +
        grad (fun a : X => χ y * p (t,a)) x = _
    have htime : fderiv ℝ (fun r : ℝ => χ y • u (r,x)) t 1 = χ y • temporalDerivative u t x :=
      congrArg (fun F : ℝ →L[ℝ] X => F 1) ((ht.hasFDerivAt.const_smul (χ y)).fderiv)
    rw [htime,partial_scaled hu,map_smul,map_zero,add_zero,lap_scaled hu,
      lap_cut hχ,grad_scaled hp,←heq]
    change χ y • temporalDerivative u t x + χ y • (χ y • advection u t x) -
      ν • (χ y • spatialLaplacian u t x + lap χ y • u (t,x)) + χ y • pressureGradient p t x =
      χ y • (temporalDerivative u t x + advection u t x - ν • spatialLaplacian u t x + pressureGradient p t x) +
        (χ y^2 - χ y) • advection u t x - (ν*lap χ y) • u (t,x)
    module
  · change component ν (localized χ u) (fun _ => (0 : Y k)) t x y +
        grad (fun b => χ b * p (t,x)) y = _
    simp [component,lap]
    simpa only [mul_comm (p (t,x))] using grad_scaled hχ (p (t,x)) y

def productEnergy (v : VF k) (t : ℝ) :=
  ∫ z : XY k, ‖(v (t,z)).1‖^2 + ‖(v (t,z)).2‖^2 ∂(volume.prod volume)

def constantEnergy (k : ℕ) (u : Velocity 2) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : XY k, ENNReal.ofReal (‖(localized (fun _ => (1 : ℝ)) u (t,z)).1‖^2 +
    ‖(localized (fun _ => (1 : ℝ)) u (t,z)).2‖^2) ∂(volume.prod volume)

theorem constant_infinite (k : ℕ) {u : Velocity 2} {t : ℝ}
    (hi : Integrable (fun x : X => ‖u (t,x)‖^2)) (h : 0 < ∫ x : X, ‖u (t,x)‖^2) :
    constantEnergy k u t = ⊤ := by
  have B := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => sq_nonneg _))
  have L := lintegral_prod_mul (μ := (volume : Measure X)) (ν := (volume : Measure (Y k)))
    hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal (g := fun _ => (1 : ℝ≥0∞)) aemeasurable_const
  have hinf : (volume : Measure (Y k)) univ = ⊤ := by simp
  simp only [mul_one,lintegral_const,one_mul,hinf,←B,
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr h).ne'] at L
  simpa [constantEnergy,localized] using L

theorem localized_energy (χ : Y k → ℝ) (u : Velocity 2) (t : ℝ) :
    productEnergy (localized χ u) t = (∫ y : Y k, χ y^2) * ∫ x : X, ‖u (t,x)‖^2 := by
  unfold productEnergy
  simp only [localized,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,norm_zero,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero]
  simpa [mul_comm] using integral_prod_mul (μ := (volume : Measure X)) (ν := (volume : Measure (Y k)))
    (fun x => ‖u (t,x)‖^2) (fun y => χ y^2)

theorem localized_integrable {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    {u : Velocity 2} {t : ℝ} (hu : Integrable (fun x : X => ‖u (t,x)‖^2)) :
    Integrable (fun z : XY k => ‖(localized χ u (t,z)).1‖^2 + ‖(localized χ u (t,z)).2‖^2)
      (volume.prod volume) := by
  have hc : HasCompactSupport (fun y : Y k => χ y ^ 2) := by
    simpa [pow_two,Pi.mul_def] using (hs.mul_left (f := χ))
  have hi : Integrable (fun y : Y k => χ y^2) (volume : Measure (Y k)) :=
    (hχ.continuous.pow 2).integrable_of_hasCompactSupport hc
  simpa [localized,norm_smul,mul_pow,mul_comm] using hu.mul_prod hi

theorem localized_core {χ : Y k → ℝ} (h0 : χ 0 = 1) (u : Velocity 2) (t : ℝ) (x : X) :
    localized χ u (t,x,0) = (u (t,x),0) := by simp [localized,h0]

def divergence (U : VF k) (t : ℝ) (x : X) (y : Y k) : ℝ :=
  (∑ i, (fderiv ℝ (fun a : X => (U (t,a,y)).1) x (coordinateVector i)) i) +
    ∑ j, (fderiv ℝ (fun b : Y k => (U (t,x,b)).2) y (coordinateVector j)) j

theorem localized_divergence (χ : Y k → ℝ) {u : Velocity 2} {t : ℝ}
    (hu : ContDiff ℝ ∞ (fun x => u (t,x))) (x : X) (y : Y k) :
    divergence (localized χ u) t x y = χ y * spatialDivergence u t x := by
  unfold divergence spatialDivergence spatialDerivative
  simp [localized,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact congrArg (fun F : X →L[ℝ] X => (F (coordinateVector i)) i)
    (((hu.differentiable (by simp) x).hasFDerivAt.const_smul (χ y)).fderiv)

def defect (ν : ℝ) (u : Velocity 2) (p : Pressure 2) (χ : Y k → ℝ) : VF k :=
  fun z => (((χ z.2.2)^2-χ z.2.2) • advection u z.1 z.2.1 -
    (ν * lap χ z.2.2) • u (z.1,z.2.1),p (z.1,z.2.1) • grad χ z.2.2)

private theorem flat_jets {χ : Y k → ℝ} {y : Y k} {c : ℝ}
    (h : χ =ᶠ[𝓝 y] fun _ => c) : lap χ y = 0 ∧ grad χ y = 0 := by
  constructor
  · apply Finset.sum_eq_zero
    intro i _
    have he : (fun b => fderiv ℝ χ b (coordinateVector i)) =ᶠ[𝓝 y] 0 := by
      filter_upwards [h.fderiv (𝕜 := ℝ)] with b hb
      simp [hb]
    rw [he.fderiv_eq]
    simp
  · unfold grad
    rw [h.fderiv_eq]
    simp

theorem defect_vanishes_off_transition (ν : ℝ) (u : Velocity 2) (p : Pressure 2)
    {χ : Y k → ℝ} {y : Y k} (h : (χ =ᶠ[𝓝 y] 0) ∨ (χ =ᶠ[𝓝 y] fun _ => 1))
    (t : ℝ) (x : X) : defect ν u p χ (t,x,y) = 0 := by
  rcases h with hz|ho
  · obtain ⟨hl,hg⟩ := flat_jets (c := 0) hz
    simp [defect,hl,hg,show χ y = 0 from hz.self_of_nhds]
  · obtain ⟨hl,hg⟩ := flat_jets ho
    simp [defect,hl,hg,show χ y = 1 from ho.self_of_nhds]

structure ExtensionForce (F : VF k) : Prop where
  smooth : ContDiff ℝ ∞ F
  support : ∃ K : Set (XY k), IsCompact K ∧ ∃ a b : ℝ, 0<a ∧ a<b ∧
    ∀ t x, (t ∉ Icc a b ∨ x ∉ K) → F (t,x)=0

theorem ExtensionForce.add {F G : VF k} (hf : ExtensionForce F) (hg : ExtensionForce G) :
    ExtensionForce (F+G) := by
  obtain ⟨K,hK,a,b,ha,hab,hf'⟩ := hf.support
  obtain ⟨L,hL,c,d,hc,hcd,hg'⟩ := hg.support
  refine ⟨hf.smooth.add hg.smooth, K ∪ L,hK.union hL,min a c,max b d,lt_min ha hc,
    (min_le_left _ _).trans_lt (hab.trans_le (le_max_left _ _)),?_⟩
  intro t x h
  have hF : F (t,x) = 0 := hf' t x (h.imp (fun ht h' => ht ⟨(min_le_left _ _).trans h'.1,
    h'.2.trans (le_max_left _ _)⟩) (fun hx h' => hx (Or.inl h')))
  have hG : G (t,x) = 0 := hg' t x (h.imp (fun ht h' => ht ⟨(min_le_right _ _).trans h'.1,
    h'.2.trans (le_max_right _ _)⟩) (fun hx h' => hx (Or.inr h')))
  simp [hF,hG]

structure Correction (k : ℕ) where
  h : VF k
  q : PF k

def pretime (k : ℕ) : Set (ℝ × XY k) := Ioo (0 : ℝ) 1 ×ˢ univ

def allowed (c : Correction k) := ContDiffOn ℝ ∞ c.h (pretime k) ∧
  ContDiffOn ℝ ∞ c.q (pretime k) ∧ (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x y, divergence c.h t x y = 0) ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, Integrable (fun z : XY k => ‖(c.h (t,z)).1‖^2 + ‖(c.h (t,z)).2‖^2)
    (volume.prod volume)) ∧ ∃ r : ℝ, 0<r ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x y, ‖y‖<r → c.h (t,x,y)=0

def correctedForce (ν : ℝ) (u : Velocity 2) (p : Pressure 2) (χ : Y k → ℝ) (c : Correction k) :=
  productResidual ν (localized χ u + c.h) (localizedPressure χ p + c.q)

def extendsOn (ν : ℝ) (u : Velocity 2) (p : Pressure 2) (χ : Y k → ℝ) (c : Correction k)
    (G : VF k) := ExtensionForce G ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z, correctedForce ν u p χ c (t,z) = G (t,z)

def cancels (ν : ℝ) (u : Velocity 2) (p : Pressure 2) (χ : Y k → ℝ) (c : Correction k) :=
  ∃ R : VF k, ExtensionForce R ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∀ z,
    correctedForce ν u p χ c (t,z) - productResidual ν (localized χ u) (localizedPressure χ p) (t,z) +
      defect ν u p χ (t,z) = R (t,z)

structure Competitor (ν : ℝ) (G : VF k) where
  v : VF k
  q : PF k
  velocity_smooth : ContDiffOn ℝ ∞ v (Ici (0 : ℝ) ×ˢ univ)
  pressure_smooth : ContDiffOn ℝ ∞ q (Ici (0 : ℝ) ×ˢ univ)
  trace_zero : ∀ z, v (0,z)=0
  divergence_free : ∀ t ∈ Ici (0 : ℝ), ∀ z : XY k, divergence v t z.1 z.2 = 0
  equation : ∀ t ∈ Ioi (0 : ℝ), ∀ z, productResidual ν v q (t,z) = G (t,z)
  finite_energy : ∃ E : ℝ, ∀ t ∈ Ici (0 : ℝ), productEnergy v t ≤ E ∧
    Integrable (fun z : XY k => ‖(v (t,z)).1‖^2 + ‖(v (t,z)).2‖^2) (volume.prod volume)

def flatContext (ν : ℝ) (u f : Velocity 2) (p : Pressure 2) (χ : Y k → ℝ)
    (t : ℝ) (x : X) : Context (Y k) X (Y k) (Correction k) where
  nu := ν
  pressure := p (t,x)
  baseEnergy := ∫ a : X, ‖u (t,a)‖^2
  cutoffSq := ∫ y : Y k, χ y^2
  localizedEnergy := productEnergy (localized χ u) t
  constantEnergy := constantEnergy k u t
  chi := χ
  lapChi := lap χ
  baseForce := f (t,x)
  nonlinear := advection u t x
  velocity := u (t,x)
  horizontal y := (productResidual ν (localized χ u) (localizedPressure χ p) (t,x,y)).1
  vertical y := (productResidual ν (localized χ u) (localizedPressure χ p) (t,x,y)).2
  gradChi := grad χ
  corePreserved := ∀ r a, localized χ u (r,a,0) = (u (r,a),0)
  admissibleCorrection := allowed
  cancelsCollar := cancels ν u p χ
  smoothTerminalForce c := ∃ G, extendsOn ν u p χ c G
  preservesSingularCore c := ∀ r ∈ Ioo (0 : ℝ) 1, ∀ a, (localized χ u + c.h) (r,a,0) = (u (r,a),0)
  excludesTargetCompetitors c := ∃ G, extendsOn ν u p χ c G ∧ ¬ Nonempty (Competitor ν G)

/-- All four deductions of M9.8 for an actual R³ candidate. The final
deduction constructs the extended full force from a smooth compact remainder
for the physical collar defect and the correction's complete residual increment. -/
theorem localizedConclusion {k : ℕ} {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (hnear : χ =ᶠ[𝓝 0] fun _ => 1)
    {t : ℝ} (ht : t ∈ Ioo 0 1) (x : X) : conclusion (flatContext ν u f p χ t x) := by
  obtain ⟨hc,rest,hi⟩ := hsource
  have hn := M9_4R.nativeSeed hν hc rest hi
  have hvel (r : ℝ) (hr : r ∈ Ioo 0 1) : ContDiff ℝ ∞ (fun a : X => u (r,a)) :=
    hc.velocity_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨⟨hr.1.le,hr.2⟩,trivial⟩)
  have hpress (r : ℝ) (hr : r ∈ Ioo 0 1) : ContDiff ℝ ∞ (fun a : X => p (r,a)) :=
    hc.pressure_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨⟨hr.1.le,hr.2⟩,trivial⟩)
  have htime (r : ℝ) (hr : r ∈ Ioo 0 1) (a : X) : DifferentiableAt ℝ (fun q : ℝ => u (q,a)) r := by
    have hu : ContDiffOn ℝ ∞ u (Ioo (0 : ℝ) 1 ×ˢ univ) := hc.velocity_smooth.mono
      (fun z hz => ⟨⟨hz.1.1.le,hz.1.2⟩,trivial⟩)
    have hpt := hu.contDiffAt (x := (r,a)) ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hr,trivial⟩)
    exact (hpt.comp r (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have he (r : ℝ) (hr : r ∈ Ioo 0 1) (a : X) (b : Y k) :=
    cutoff_residual hχ (hvel r hr) (hpress r hr) a (htime r hr a) (hc.navier_stokes r hr a) b
  have hF : ExtensionForce (localized χ f) := by
    have hg : ContDiff ℝ ∞ (fun z : ℝ × XY k => f (z.1,z.2.1)) :=
      hc.force_smooth.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    refine ⟨((hχ.comp (contDiff_snd.comp contDiff_snd)).smul hg).prodMk contDiff_const,?_⟩
    obtain ⟨a,b,ha,hab,hoff⟩ := hn.force.time_support
    refine ⟨(Prod.snd '' tsupport f) ×ˢ tsupport χ,(hc.force_support.1.image continuous_snd).prod hs,
      a,b,ha,hab,?_⟩
    intro r z hz
    rcases hz with hr|hx
    · have hft : f (r,z.1)=0 := congrFun (hoff r hr) z.1
      simp [localized,hft]
    · by_cases hbase : z.1 ∈ Prod.snd '' tsupport f
      · have hb := image_eq_zero_of_notMem_tsupport (f := χ) (fun hy => hx ⟨hbase,hy⟩)
        simp [localized,hb]
      · have hb : f (r,z.1)=0 := image_eq_zero_of_notMem_tsupport (fun hz => hbase ⟨_,hz,rfl⟩)
        simp [localized,hb]
  obtain ⟨E,hE,hbound⟩ := hn.bounded_energy
  refine ⟨constant_infinite k (hbound t ⟨ht.1.le,ht.2⟩).1,
    ⟨localized_energy χ u t,localized_core hnear.self_of_nhds u⟩,
    fun y => ⟨congrArg Prod.fst (he t ht x y),congrArg Prod.snd (he t ht x y)⟩,?_⟩
  intro c _ hcancel
  obtain ⟨R,hR,heq⟩ := hcancel
  refine ⟨localized χ f + R,hF.add hR,?_⟩
  intro r hr z
  have hsplit : productResidual ν (localized χ u) (localizedPressure χ p) (r,z) =
      localized χ f (r,z) + defect ν u p χ (r,z) := by
    rw [he r hr z.1 z.2]
    apply Prod.ext
    · exact add_sub_assoc _ _ _
    · exact (zero_add _).symm
  have h := heq r hr z
  rw [hsplit] at h
  change _ = localized χ f (r,z) + R (r,z)
  rw [← h]
  abel

/-- Every terminal left-neighborhood contains a time when the constant
suspension has infinite energy and the localized suspension has finite energy. -/
theorem cofinal_energy_obstruction (k : ℕ) {ν : ℝ} (hν : 0 < ν)
    {u f : Velocity 2} {p : Pressure 2} {K : Set X}
    (hsource : M9_4R.sourceData ν ⟨u,p,f,K⟩) {χ : Y k → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) {s : ℝ} (ht : s ∈ Ico 0 1) :
    ∃ t ∈ Ioo s 1, constantEnergy k u t = ⊤ ∧
      Integrable (fun z : XY k => ‖(localized χ u (t,z)).1‖^2 + ‖(localized χ u (t,z)).2‖^2)
        (volume.prod volume) := by
  obtain ⟨hc,rest,hi⟩ := hsource
  have hn := M9_4R.nativeSeed hν hc rest hi
  obtain ⟨t,htt,x,hx⟩ := hn.terminal_blowup.exists_nonzero_after ht
  have ht1 : t ∈ Ico 0 1 := ⟨ht.1.trans htt.1.le,htt.2⟩
  obtain ⟨E,hE,hbound⟩ := hn.bounded_energy
  have hint : Integrable (fun y : X => ‖u (t,y)‖^2) := (hbound t ht1).1
  have hu : Continuous (fun y : X => u (t,y)) :=
    (hc.velocity_smooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht1,trivial⟩)).continuous
  refine ⟨t,htt,constant_infinite k hint (lt_of_le_of_ne (integral_nonneg (fun _ => sq_nonneg _)) ?_),
    localized_integrable hχ hs hint⟩
  intro heq
  have hAE := (integral_eq_zero_iff_of_nonneg (fun y : X => sq_nonneg ‖u (t,y)‖) hint).mp heq.symm
  have H := (Continuous.ae_eq_iff_eq volume (hu.norm.pow 2) continuous_const).mp hAE
  exact hx (norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun H x)))

end

end AttackOnStokes.Bridges.M9_8
