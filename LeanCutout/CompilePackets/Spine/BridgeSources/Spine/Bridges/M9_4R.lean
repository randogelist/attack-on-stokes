import NavierStokes.R3.ProblemStatement
import MethbokeAddon.FDSNR3.CompactSchwartz
import Spine.Bridges.Prelude

/-! # M9.4R · FDSN_WHOLE_SPACE_THREE_DIMENSIONAL_SEED_ADAPTER

Scope. Use the accepted theorem_1_1_with_dissipation at upstream f9e8bc5. Its
CandidateProperties, energy inequality, integrated dissipation and exclusion of
GlobalFiniteEnergySolution concern the same fields and force. Match Methboke’s FDSNR3.Seed at
fb78468.

Registered identity. For ν>0 the same selected R³ fields yield FDSNR3.Seed(ν,1,u,p,f) and
¬Nonempty(GlobalFiniteEnergySolution(ν,f)).

Proof status in the dossier. Derived on the registered inputs. The whole-space source does not
exclude arbitrary infinite-energy competitors. Matching spatial operators, within-time
derivatives and physical integrals between foundations remains a consumer obligation.

Dossier: endpoints/subspines/M9.4R.md
-/

namespace AttackOnStokes.Bridges.M9_4R

noncomputable section

open MeasureTheory
open scoped Topology ENNReal BigOperators InnerProductSpace

/-- Parameters to identify with the native objects at this bridge and horizon. -/
structure Context (W : Type*) where
  source : ℝ → W → Prop
  seed : ℝ → W → Prop
  fromRest : W → Prop
  finiteEnergy : W → Prop
  finiteDissipation : W → Prop
  coreGrowth : W → Prop
  schwartzOnCompactSlabs : W → Prop
  globalUniformlyFiniteEnergyCompetitor : ℝ → W → Prop

variable {W : Type*} (ctx : Context W)

/-- Choose one R³ witness carrying rest, dissipation and competitor exclusion together. Inputs:
theorem_1_1_with_initial_rest, candidate_energy_estimates. -/
def step1 : Prop :=
  ∀ nu : ℝ, 0 < nu → ∃ w, ctx.source nu w ∧ ctx.fromRest w ∧ ctx.finiteDissipation w ∧ ¬
    ctx.globalUniformlyFiniteEnergyCompetitor nu w

/-- Compact support gives the required Schwartz bounds on each compact preterminal slab. Inputs: S1,
CandidateProperties, localSchwartz_of_compact_spatialCarrier. -/
def step2 : Prop :=
  ∀ nu w, ctx.source nu w → ctx.schwartzOnCompactSlabs w

/-- The physical seed carries an actual energy bound, dissipation and fixed-core blowup. Inputs: S1,
candidate_energy_estimates, CandidateProperties, CompactLocalBlowup, Seed. -/
def step3 : Prop :=
  ∀ nu w, ctx.source nu w → ctx.finiteEnergy w ∧ ctx.finiteDissipation w ∧ ctx.coreGrowth w ∧
    ctx.seed nu w

/-- The whole-space exclusion has a fixed competitor class. Inputs: S1, GlobalFiniteEnergySolution,
theorem_1_1_with_initial_rest. -/
def step4 : Prop :=
  ∀ nu : ℝ, 0 < nu → ∃ w, ctx.source nu w ∧ ctx.seed nu w ∧ ctx.fromRest w ∧ ctx.finiteEnergy w ∧
    ctx.finiteDissipation w ∧ ctx.coreGrowth w ∧ ctx.schwartzOnCompactSlabs w ∧ ¬
    ctx.globalUniformlyFiniteEnergyCompetitor nu w

/-- Scoped conclusion of the dossier. -/
def conclusion : Prop :=
  step4 ctx

end

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology InnerProductSpace
open NavierStokesR3.ProblemStatement
open SingularClosure

abbrev curryVelocity (u : VelocityField) : Velocity := fun t x => u (t,x)
abbrev curryPressure (p : PressureField) : Pressure := fun t x => p (t,x)

private theorem pressure_compatible (p : PressureField) (t : ℝ) (x : Vec) :
    NavierStokes.ProblemStatement.pressureGradient p t x = SingularClosure.gradient (curryPressure p t) x := by
  ext i
  change (EuclideanSpace.proj i)
    (∑ j : Fin 3, fderiv ℝ (fun y => p (t,y)) x (unitVector j) • unitVector j) = _
  simp [map_sum,map_smul,unitVector,SingularClosure.gradient]

private theorem momentum_interior {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set Space} (hc : CandidateProperties ν u p f K) {t : ℝ} (ht : t ∈ Ioo 0 1) (x : Vec) :
    timeDerivative (curryVelocity u) t x + convection (curryVelocity u t) x + SingularClosure.gradient (curryPressure p t) x =
      ν • laplacian (curryVelocity u t) x + curryVelocity f t x := by
  have htD : timeDerivative (curryVelocity u) t x = NavierStokes.ProblemStatement.temporalDerivative u t x := by
    unfold timeDerivative NavierStokes.ProblemStatement.temporalDerivative
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht.1)]
    rfl
  have he := hc.navier_stokes t ht x
  unfold navierStokesResidual at he
  rw [pressure_compatible] at he
  rw [htD]
  change NavierStokes.ProblemStatement.temporalDerivative u t x +
    NavierStokes.ProblemStatement.advection u t x + _ = ν • NavierStokes.ProblemStatement.spatialLaplacian u t x + f (t,x)
  rw [←he]
  abel

private theorem zero_seam {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set Space}
    (hc : CandidateProperties ν u p f K)
    (rest : ∀ t : ℝ, |t| ≤ 3/8 → ∀ x : Space, u (t,x) = 0 ∧ p (t,x) = 0) (x : Vec) :
    timeDerivative (curryVelocity u) 0 x + convection (curryVelocity u 0) x + SingularClosure.gradient (curryPressure p 0) x =
      ν • laplacian (curryVelocity u 0) x + curryVelocity f 0 x := by
  have hU : curryVelocity u 0 = 0 := funext fun y => (rest 0 (by norm_num) y).1
  have hP : curryPressure p 0 = 0 := funext fun y => (rest 0 (by norm_num) y).2
  have hF : f (0,x) = 0 := image_eq_zero_of_notMem_tsupport (by
    intro hz
    exact (lt_irrefl (0 : ℝ)) (hc.force_support.2 hz).1)
  have zg : (fun t => u (t,x)) =ᶠ[𝓝 0] 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : -(3/8 : ℝ) < 0) (by norm_num : (0 : ℝ) < 3/8)] with t ht
    exact (rest t (abs_le.mpr ⟨ht.1.le,ht.2.le⟩) x).1
  have htime : timeDerivative (curryVelocity u) 0 x = 0 := by
    unfold timeDerivative
    change derivWithin (fun t => u (t,x)) (Ici 0) 0 = 0
    rw [(zg.filter_mono nhdsWithin_le_nhds).derivWithin_eq (s := Ici (0 : ℝ)) zg.self_of_nhds]
    simp
  change _ = _ + f (0,x)
  rw [htime,hU,hP,hF]
  have hd (i : Fin 3) : coordinateDerivative (0 : Field) i = 0 := by
    funext y
    simp [coordinateDerivative]
  simp [convection,SingularClosure.gradient,laplacian,hd]
  rfl

private theorem support_interval {f : VelocityField} (hc : CompactPositiveTimeSupport f) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ ∀ t ∉ Icc a b, curryVelocity f t = 0 := by
  let L : Set ℝ := Prod.fst '' tsupport f
  have hL : IsCompact L := hc.1.image continuous_fst
  by_cases hne : L.Nonempty
  · obtain ⟨a,ha,hle⟩ := hL.exists_isLeast hne
    obtain ⟨b,hb,hge⟩ := hL.exists_isGreatest hne
    have hpos : 0 < a := by
      obtain ⟨z,hz,rfl⟩ := ha
      exact (hc.2 hz).1
    refine ⟨a,b+1,hpos,by linarith [hle hb],?_⟩
    intro t ht
    funext x
    change f (t,x) = 0
    apply image_eq_zero_of_notMem_tsupport
    intro hz
    exact ht ⟨hle ⟨(t,x),hz,rfl⟩,(hge ⟨(t,x),hz,rfl⟩).trans (by linarith)⟩
  · refine ⟨1,2,by norm_num,by norm_num,?_⟩
    intro t _
    funext x
    change f (t,x) = 0
    exact image_eq_zero_of_notMem_tsupport (fun hz => hne ⟨t,⟨(t,x),hz,rfl⟩⟩)

private theorem force_admission {f : VelocityField} (hf : ContDiff ℝ ∞ f)
    (hs : CompactPositiveTimeSupport f) : MethbokeAddon.FDSNR3.AdmissibleForce (curryVelocity f) := by
  refine ⟨hf,?_,support_interval hs⟩
  intro N n
  let J := MethbokeAddon.FDSNR3.weightedJet N n (curryVelocity f)
  have hc : Continuous J := ((continuous_const.add continuous_snd.norm).pow N).mul
    ((hf.continuous_iteratedFDeriv (m := n) (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n).le).norm)
  obtain ⟨B,hB⟩ := hs.1.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 B,le_max_left _ _,?_⟩
  intro z
  by_cases hz : z ∈ tsupport f
  · exact (le_abs_self _).trans ((hB z hz).trans (le_max_right _ _))
  · have g := notMem_tsupport_iff_eventuallyEq.mp hz
    have d := (g.iteratedFDeriv ℝ n).self_of_nhds
    change (1+‖z.2‖)^N * ‖iteratedFDeriv ℝ n f z‖ ≤ _
    simp [d]

/-- On the source side the finite coordinate sum is outside the physical volume integral. -/
def sourceDissipation (u : VelocityField) (t : ℝ) : ℝ :=
  ∑ i : Fin 3, ∫ x : Space, ‖coordinateDerivative (curryVelocity u t) i x‖ ^ 2

private theorem finite_dissipation {ν : ℝ} {u f : VelocityField} {p : PressureField} {K : Set Space}
    (hc : CandidateProperties ν u p f K) (hi : IntegrableOn (sourceDissipation u) (Ico 0 1)) :
    MethbokeAddon.FDSNR3.FiniteDissipation 1 (curryVelocity u) := by
  have intTerm (t : ℝ) (ht : t ∈ Ico 0 1) (i : Fin 3) :
      Integrable (fun x : Space => ‖coordinateDerivative (curryVelocity u t) i x‖ ^ 2) := by
    have hcomp : HasCompactSupport (curryVelocity u t) :=
      hc.support_compact.of_isClosed_subset (isClosed_tsupport _) (hc.velocity_support t ht)
    have hsm : ContDiff ℝ ∞ (curryVelocity u t) := hc.velocity_smooth.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun _ => ⟨ht,trivial⟩)
    have hd : ContDiff ℝ ∞ (coordinateDerivative (curryVelocity u t) i) :=
      (hsm.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    exact (hd.norm_sq ℝ).continuous.integrable_of_hasCompactSupport
      ((hcomp.fderiv_apply ℝ (unitVector i)).comp_left (g := fun w : Vec => ‖w‖ ^ 2) (by simp))
  refine ⟨fun t ht => integrable_finsetSum _ (fun i _ => intTerm t ht i),?_⟩
  apply (hi.mono_set Ioo_subset_Ico_self).congr_fun _ measurableSet_Ioo
  intro t ht
  exact (integral_finsetSum _ (fun i _ => intTerm t ⟨ht.1.le,ht.2⟩ i)).symm

/-- The receiving Seed is constructed from one actual upstream candidate
carrying its initial rest and its integrated viscous dissipation. -/
theorem nativeSeed {ν : ℝ} (hν : 0 < ν) {u f : VelocityField} {p : PressureField} {K : Set Space}
    (hc : CandidateProperties ν u p f K)
    (rest : ∀ t : ℝ, |t| ≤ 3/8 → ∀ x : Space, u (t,x) = 0 ∧ p (t,x) = 0)
    (hi : IntegrableOn (sourceDissipation u) (Ico 0 1)) :
    MethbokeAddon.FDSNR3.Seed ν 1 (curryVelocity u) (curryPressure p) (curryVelocity f) := by
  have hzero (t : ℝ) (ht : t ∈ Ico 0 1) (x : Vec) (hx : x ∉ K) : u (t,x) = 0 :=
    image_eq_zero_of_notMem_tsupport (f := fun y => u (t,y)) (fun hz => hx (hc.velocity_support t ht hz))
  have hs : ContDiffOn ℝ ∞ u (MethbokeAddon.FDSNR3.preterminalSpacetime 1) := by
    apply hc.velocity_smooth.mono
    exact fun z hz => ⟨hz,trivial⟩
  refine ⟨hν,zero_lt_one,⟨hs,hc.pressure_smooth.mono (fun z hz => ⟨hz,trivial⟩),
    hc.divergence_free,?_⟩,
    MethbokeAddon.FDSNR3.localSchwartz_of_compact_spatialCarrier hc.support_compact hs hzero,
    force_admission hc.force_smooth hc.force_support,?_,finite_dissipation hc hi,?_⟩
  · intro t ht x
    rcases ht.1.eq_or_lt with he|ht'
    · subst t
      exact zero_seam hc rest x
    · exact momentum_interior hc ⟨ht',ht.2⟩ x
  · obtain ⟨E,hE,hbound⟩ := hc.energy_bounded
    refine ⟨2*E,mul_nonneg (by norm_num) hE,?_⟩
    intro t ht
    obtain ⟨hint,hB⟩ := hbound t ht
    refine ⟨hint,?_⟩
    unfold kineticEnergy at hB
    change (∫ x, ‖u (t,x)‖^2) ≤ 2*E
    linarith
  · refine ⟨K,hc.support_compact,?_⟩
    intro s hs M hM
    obtain ⟨t,x,ht,hs',hl⟩ := hc.speed_unbounded (M+1) (by linarith) (1-s) (by linarith [hs.2])
    refine ⟨t,⟨by linarith,ht.2⟩,x,?_,by change M < ‖u (t,x)‖; linarith⟩
    by_contra hn
    rw [hzero t ⟨ht.1.le,ht.2⟩ x hn,norm_zero] at hl
    linarith

structure Witness where
  velocity : VelocityField
  pressure : PressureField
  force : VelocityField
  carrier : Set Space

def sourceData (ν : ℝ) (w : Witness) :=
  CandidateProperties ν w.velocity w.pressure w.force w.carrier ∧
  (∀ t : ℝ, |t| ≤ 3/8 → ∀ x : Space, w.velocity (t,x) = 0 ∧ w.pressure (t,x) = 0) ∧
  IntegrableOn (sourceDissipation w.velocity) (Ico 0 1)

def receivingContext : Context Witness where
  source := sourceData
  seed ν w := MethbokeAddon.FDSNR3.Seed ν 1 (curryVelocity w.velocity)
    (curryPressure w.pressure) (curryVelocity w.force)
  fromRest w := ∀ x, w.velocity (0,x) = 0
  finiteEnergy w := MethbokeAddon.FDSNR3.BoundedEnergy 1 (curryVelocity w.velocity)
  finiteDissipation w := MethbokeAddon.FDSNR3.FiniteDissipation 1 (curryVelocity w.velocity)
  coreGrowth w := MethbokeAddon.FDSNR3.CompactLocalBlowup 1 (curryVelocity w.velocity)
  schwartzOnCompactSlabs w := MethbokeAddon.FDSNR3.LocalSchwartz 1 (curryVelocity w.velocity)
  globalUniformlyFiniteEnergyCompetitor ν w := Nonempty (GlobalFiniteEnergySolution ν w.force)

/-- This is the common producer interface for a *single* witness. Its
candidate, initial rest and competitor exclusion are the fields of
`theorem_1_1_with_initial_rest`; `candidate_energy_estimates` supplies
the time integrability for that candidate. -/
def ProducerStatement : Prop := ∀ ν : ℝ, 0 < ν →
  ∃ u : VelocityField, ∃ p : PressureField, ∃ f : VelocityField, ∃ K : Set Space,
    CandidateProperties ν u p f K ∧ ¬ Nonempty (GlobalFiniteEnergySolution ν f) ∧
    (∀ t : ℝ, |t| ≤ 3/8 → ∀ x : Space, u (t,x) = 0 ∧ p (t,x) = 0) ∧
    IntegrableOn (sourceDissipation u) (Ico 0 1)

/-- Converts the pinned upstream candidate into the literal receiving
FDSNR3.Seed and carries its exact global finite-energy competitor exclusion. -/
theorem nativeConclusionOfProducer (producer : ProducerStatement) : conclusion receivingContext := by
  intro ν hν
  obtain ⟨u,p,f,K,hc,hn,hr,hd⟩ := producer ν hν
  have seed := nativeSeed hν hc hr hd
  exact ⟨⟨u,p,f,K⟩,⟨hc,hr,hd⟩,seed,hc.zero_initial_velocity,seed.bounded_energy,
    seed.finite_dissipation,seed.terminal_blowup,seed.local_schwartz,hn⟩

end

end AttackOnStokes.Bridges.M9_4R
