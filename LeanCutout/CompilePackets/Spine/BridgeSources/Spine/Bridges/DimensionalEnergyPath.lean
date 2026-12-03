import QFA.Endpoints.Energy.ProductBudget
import Spine.Bridges.DimensionalAdmission
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Fourier.AddCircle

namespace AttackOnStokes.Bridges.D3_QFB.EnergyPath
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

noncomputable section

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Space (d : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  translate : Ω → Vec d → Ω
  zeroMean : Bool

def euclidean (d : ℕ) : Space d (Vec d) := ⟨volume,fun x y => x+y,false⟩
def periodic (d : ℕ) : Space d (UnitAddTorus (Fin d)) :=
  ⟨Measure.pi (fun _ => (AddCircle.haarAddCircle : Measure (AddCircle (1:ℝ)))),
   fun x y i => x i+(y i : AddCircle (1:ℝ)),true⟩

variable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] (M : Space d Ω)
abbrev Field := Lp (Vec d) 2 M.μ
abbrev Velocity := ℝ → Ω → Vec d
abbrev Gradient := ℝ → Fin d → Ω → Vec d

def dx {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : Ω → F) (i : Fin d) (x : Ω) : F :=
  deriv (fun s : ℝ => u (M.translate x (s • EuclideanSpace.single i 1))) 0

def test {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : Ω → F) :=
  HasCompactSupport v ∧ ∀ x, ContDiff ℝ ∞ (fun z => v (M.translate x z))

def weakDiv (u : Ω → Vec d) := ∀ φ : Ω → ℝ, test M φ →
  (∫ x, ∑ i, u x i * dx M φ i x ∂M.μ) = 0

def weakGradient (u : Ω → Vec d) (g : Fin d → Ω → Vec d) :=
  ∀ i (φ : Ω → Vec d), test M φ →
    (∫ x, ⟪g i x,φ x⟫_ℝ ∂M.μ) = -(∫ x, ⟪u x,dx M φ i x⟫_ℝ ∂M.μ)

def dissip (g : Gradient (d:=d) (Ω:=Ω)) (t : ℝ) :=
  ∫ x, ∑ i, ‖g t i x‖^2 ∂M.μ

def weakTest (φ : Velocity (d:=d) (Ω:=Ω)) :=
  HasCompactSupport (Function.uncurry φ) ∧
  (∀ x, ContDiff ℝ ∞ (fun z : ℝ × Vec d => φ z.1 (M.translate x z.2))) ∧
  ∀ t x, ∑ i, dx M (φ t) i x i = 0

def weakEquation (ν : ℝ) (a : Field M) (u : Velocity (d:=d) (Ω:=Ω)) (g : Gradient (d:=d) (Ω:=Ω)) :=
  ∀ φ, weakTest M φ →
    (∫ t in Ici 0, ∫ x, ⟪u t x,deriv (fun s => φ s x) t⟫_ℝ +
      (∑ i, u t x i * ⟪u t x, dx M (φ t) i x⟫_ℝ) -
      ν*(∑ i, ⟪g t i x,dx M (φ t) i x⟫_ℝ) ∂M.μ) +
    (∫ x, ⟪a x,φ 0 x⟫_ℝ ∂M.μ) = 0

/-- Global unforced energy-inequality velocities, using the weak equation
against all smooth compactly supported solenoidal tests. Spatial fields
are L² equivalence classes at every nonnegative time. -/
structure Witness (ν : ℝ) (a : Field M) (U : ℝ → Field M) where
  raw : Velocity (d:=d) (Ω:=Ω)
  grad : Gradient (d:=d) (Ω:=Ω)
  represents : ∀ t, 0 ≤ t → (fun x => U t x) =ᵐ[M.μ] raw t
  measurableRaw : AEStronglyMeasurable (Function.uncurry raw) ((volume.restrict (Ici 0)).prod M.μ)
  measurableGrad : ∀ i, AEStronglyMeasurable (fun z : ℝ × Ω => grad z.1 i z.2) ((volume.restrict (Ici 0)).prod M.μ)
  gradient : ∀ᵐ t ∂volume.restrict (Ici 0), (∀ i, MemLp (grad t i) 2 M.μ) ∧ weakGradient M (raw t) (grad t)
  divFree : ∀ t, 0 ≤ t → weakDiv M (raw t)
  mean : M.zeroMean = true → ∀ t, 0 ≤ t → (∫ x, raw t x ∂M.μ) = 0
  finiteDissipation : ∀ t, 0 ≤ t → IntegrableOn (dissip M grad) (Icc 0 t)
  weakContinuous : ∀ v : Field M, ContinuousOn (fun t => ⟪U t,v⟫_ℝ) (Ici 0)
  initial : U 0 = a
  initialLimit : Tendsto U (𝓝[≥] 0) (𝓝 a)
  equation : weakEquation M ν a raw grad
  energy : ∀ t, 0 ≤ t → ‖U t‖^2+2*ν*(∫ r in Icc 0 t,dissip M grad r) ≤ ‖a‖^2
  laterEnergy : ∀ᵐ s ∂volume.restrict (Ici 0), ∀ t, s ≤ t →
    ‖U t‖^2+2*ν*(∫ r in Icc s t,dissip M grad r) ≤ ‖U s‖^2

private theorem zero_witness (ν : ℝ) (U : ℝ → Field M) (zero : ∀ t, 0 ≤ t → U t=0) : Nonempty (Witness M ν 0 U) := by
  refine ⟨⟨fun _ _ => 0, fun _ _ _ => 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, zero 0 le_rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro t h; rw [zero t h]; exact Lp.coeFn_zero _ _ _
  · exact aestronglyMeasurable_const
  · intro i; exact aestronglyMeasurable_const
  · exact .of_forall fun _ => ⟨fun _ => MemLp.zero,by simp [weakGradient]⟩
  · intro _ _; simp [weakDiv]
  · simp
  · intro t _
    have he : dissip M (fun _ _ _ => 0) = fun _ => 0 := by funext r; simp [dissip]
    rw [he]; exact integrableOn_zero
  · intro v
    exact (continuousOn_const (c:=(0:ℝ))).congr (fun t ht => by simp [zero t ht])
  · apply tendsto_const_nhds.congr' _
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (zero t ht).symm
  · intro φ _
    have hz := Lp.coeFn_zero (Vec d) 2 M.μ
    have base : (∫ x, ⟪(0 : Field M) x,φ 0 x⟫_ℝ ∂M.μ)=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      change ⟪(0 : Field M) x,φ 0 x⟫_ℝ=0
      rw [hx]; simp
    rw [base]; simp
  · intro t h; simp [zero t h,dissip]
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs t hst
    simp [zero s hs,zero t (hs.trans hst),dissip]

private theorem vanish {ν : ℝ} (hν : 0 < ν) {U : ℝ → Field M} (h : Witness M ν 0 U) :
    ∀ t, 0 ≤ t → U t=0 := by
  intro t ht
  have e := h.energy t ht
  norm_num at e
  have d0 : 0 ≤ ∫ r in Icc 0 t,dissip M h.grad r := integral_nonneg (fun _ => integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  apply norm_eq_zero.mp
  nlinarith only [e,mul_nonneg (show 0≤2*ν by positivity) d0,sq_nonneg ‖U t‖,norm_nonneg (U t)]

/-- The zero energy datum has a global physical Leray–Hopf path in every
dimension on either domain. Every competing path is identically zero at
each nonnegative time as an L² velocity. Every shift is a Leray–Hopf path
from its own trace and agrees with every competitor from that trace. -/
theorem zero_tail {ν : ℝ} (hν : 0<ν) :
    Nonempty (Witness M ν 0 (fun _ => 0)) ∧ ∀ (U : ℝ → Field M) (h : Witness M ν 0 U),
    (∀ t, 0≤t → U t=0) ∧
    ∀ δ, 0≤δ →
      (∀ t, δ≤t → ‖U t‖^2+2*ν*(∫ r in Icc δ t,dissip M h.grad r)=‖U δ‖^2) ∧
      Nonempty (Witness M ν (U δ) (fun t => U (t+δ))) ∧
      ∀ V : ℝ → Field M, Nonempty (Witness M ν (U δ) V) → ∀ t, 0≤t → V t=U (t+δ) := by
  refine ⟨zero_witness M ν _ (fun _ _ => rfl),?_⟩
  intro U h
  have z := vanish M hν h
  refine ⟨z,?_⟩
  intro δ hδ
  rw [z δ hδ]
  refine ⟨?_,zero_witness M ν _ (fun t ht => z _ (add_nonneg ht hδ)),?_⟩
  · intro t ht
    have ht' := hδ.trans ht
    have hn (r : ℝ) : 0 ≤ dissip M h.grad r := integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have sub : (∫ r in Icc δ t,dissip M h.grad r) ≤ ∫ r in Icc 0 t,dissip M h.grad r :=
      setIntegral_mono_set (h.finiteDissipation t ht') (.of_forall fun _ => hn _) (.of_forall fun _ hk => ⟨hδ.trans hk.1,hk.2⟩)
    have lo : 0 ≤ ∫ r in Icc δ t,dissip M h.grad r := integral_nonneg hn
    have e := h.energy t ht'
    rw [z t ht'] at e ⊢
    norm_num at e
    simp only [norm_zero, pow_succ, pow_zero, mul_zero, zero_add]
    exact le_antisymm ((mul_le_mul_of_nonneg_left sub (by positivity)).trans e) (mul_nonneg (by positivity) lo)
  · rintro V ⟨hv⟩ t ht; rw [vanish M hν hv t ht,z _ (add_nonneg ht hδ)]

/-- A classical representative with smooth pressure, pointwise divergence
and the ordinary unforced momentum equation on the indicated tail. -/
def smoothTail (ν : ℝ) (U : ℝ → Field M) (δ : ℝ) :=
  ∃ (v : Velocity (d:=d) (Ω:=Ω)) (p : ℝ → Ω → ℝ),
    (∀ x, ContDiffOn ℝ ∞ (fun z : ℝ × Vec d => v z.1 (M.translate x z.2)) (Ici δ ×ˢ univ)) ∧
    (∀ x, ContDiffOn ℝ ∞ (fun z : ℝ × Vec d => p z.1 (M.translate x z.2)) (Ici δ ×ˢ univ)) ∧
    (∀ t, δ≤t → (fun x => U t x) =ᵐ[M.μ] v t) ∧
    ∀ t, δ≤t → ∀ x, (∑ i,dx M (v t) i x i)=0 ∧
      deriv (fun s => v s x) t + (∑ i, v t x i • dx M (v t) i x) +
        (∑ i, dx M (p t) i x • EuclideanSpace.single i 1) =
      ν • (∑ i, dx M (dx M (v t) i) i x)

theorem zero_smooth {ν : ℝ} (hν : 0<ν) {U : ℝ → Field M} (h : Witness M ν 0 U) {δ : ℝ} (hδ : 0≤δ) :
    smoothTail M ν U δ := by
  refine ⟨fun _ _ => 0,fun _ _ => 0,fun _ => contDiffOn_const,fun _ => contDiffOn_const,?_,?_⟩
  · intro t ht; rw [vanish M hν h t (hδ.trans ht)]; exact Lp.coeFn_zero _ _ _
  · intro t _ x; simp [dx]


/-- Good starting times retain the actual weak gradient and the physical
energy inequality against every later observation time. -/
def good {ν : ℝ} {a : Field M} {U : ℝ → Field M} (h : Witness M ν a U) (s : ℝ) :=
  ((∀ i, MemLp (h.grad s i) 2 M.μ) ∧ weakGradient M (h.raw s) (h.grad s)) ∧
  ∀ t, s ≤ t → ‖U t‖^2 + 2*ν*(∫ r in Icc s t,dissip M h.grad r) ≤ ‖U s‖^2

omit [TopologicalSpace Ω] in
private theorem gradient_nonneg (g : Gradient (d:=d) (Ω:=Ω)) (t : ℝ) : 0 ≤ dissip M g t :=
  integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- The later-energy inequality controls the strong trace defect and the
accumulated physical dissipation by a single weakly continuous pairing. -/
theorem good_trace_bound {ν : ℝ} {a : Field M} {U : ℝ → Field M}
    {h : Witness M ν a U} {s t : ℝ} (hs : good M h s) (ht : s ≤ t) :
    ‖U t - U s‖^2 + 2*ν*(∫ r in Icc s t, dissip M h.grad r) ≤
      2 * (‖U s‖^2 - ⟪U t, U s⟫_ℝ) := by
  rw [norm_sub_sq_real]
  linarith [hs.2 t ht]

/-- Every nonnegative good starting time on the original Leray–Hopf path
is a strong right L² trace, and the original gradient spends vanishing
energy on the shrinking restart interval. This applies to the actual
good times selected by the dimension-three and dimension-four cutoffs. -/
theorem good_right_trace {ν : ℝ} (hν : 0 < ν) {a : Field M} {U : ℝ → Field M}
    {h : Witness M ν a U} {s : ℝ} (hs₀ : 0 ≤ s) (hs : good M h s) :
    Tendsto U (𝓝[≥] s) (𝓝 (U s)) ∧
    Tendsto (fun t => ∫ r in Icc s t, dissip M h.grad r) (𝓝[≥] s) (𝓝 0) := by
  have pairing : Tendsto (fun t => ⟪U t, U s⟫_ℝ) (𝓝[≥] s) (𝓝 ⟪U s, U s⟫_ℝ) :=
    ((h.weakContinuous (U s)) s hs₀).mono (Ici_subset_Ici.mpr hs₀)
  have bound : Tendsto (fun t => 2 * (‖U s‖^2 - ⟪U t, U s⟫_ℝ)) (𝓝[≥] s) (𝓝 0) := by
    rw [real_inner_self_eq_norm_sq] at pairing
    rw [show (0 : ℝ) = 2 * (‖U s‖^2 - ‖U s‖^2) by ring]
    exact
      (tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := ‖U s‖^2)).sub pairing)
  have diss_nonneg (t : ℝ) : 0 ≤ ∫ r in Icc s t, dissip M h.grad r :=
    integral_nonneg (gradient_nonneg M h.grad)
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp bound).2 (ε^2) (by positivity)] with t ht small
    rw [dist_eq_norm]
    have b := good_trace_bound M hs ht
    nlinarith only [b, small, mul_nonneg (show 0 ≤ 2*ν by positivity) (diss_nonneg t), hε,
      norm_nonneg (U t - U s)]
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, (tendsto_order.mp bound).2 (2*ν*ε) (by positivity)] with t ht small
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (diss_nonneg t)]
    apply lt_of_mul_lt_mul_left (a := 2*ν) _ (by positivity)
    linarith only [good_trace_bound M hs ht, small, sq_nonneg ‖U t - U s‖]

private theorem kinetic_le {ν : ℝ} (hν : 0<ν) {a : Field M} {U : ℝ → Field M} (h : Witness M ν a U)
    (t : ℝ) (ht : 0≤t) : ‖U t‖^2 ≤ ‖a‖^2 :=
  (le_add_of_nonneg_right (mul_nonneg (show 0≤2*ν by positivity) (integral_nonneg (gradient_nonneg M h.grad)))).trans (h.energy t ht)

private theorem budgets {ν : ℝ} (hν : 0<ν) {a : Field M} {U : ℝ → Field M} (h : Witness M ν a U)
    {δ : ℝ} (hδ : 0≤δ) :
    (∀ᵐ r ∂volume.restrict (Ioo 0 δ), good M h r) ∧ IntegrableOn (dissip M h.grad) (Ioo 0 δ) ∧
    2*ν*(∫ r in Ioo 0 δ,dissip M h.grad r) ≤ ‖a‖^2 := by
  have sub : Ioo (0:ℝ) δ ⊆ Ici 0 := fun _ h => h.1.le
  have sub' : Ioo (0:ℝ) δ ⊆ Icc 0 δ := fun _ h => ⟨h.1.le,h.2.le⟩
  have fi := h.finiteDissipation δ hδ
  refine ⟨(h.gradient.and h.laterEnergy).filter_mono (ae_mono (Measure.restrict_mono sub le_rfl)),fi.mono_set sub',?_⟩
  have le : (∫ r in Ioo 0 δ,dissip M h.grad r) ≤ ∫ r in Icc 0 δ,dissip M h.grad r :=
    setIntegral_mono_set fi (.of_forall fun _ => gradient_nonneg M _ _) (.of_forall fun _ => @sub' _)
  exact (mul_le_mul_of_nonneg_left le (by positivity)).trans ((le_add_of_nonneg_left (sq_nonneg ‖U δ‖)).trans (h.energy δ hδ))

/-- Dimension four: every physical weak path admits a good start with
small full gradient on either domain after the indicated common cutoff. -/
theorem four_gradient {Ω' : Type*} [MeasurableSpace Ω'] [TopologicalSpace Ω'] (S : Space 4 Ω')
    {ν ε : ℝ} (hν : 0<ν) (hε : 0<ε) {a : Field S} {U : ℝ → Field S} (h : Witness S ν a U)
    {δ : ℝ} (hδ : Admission.fourCutoff (‖a‖^2) ε ν < δ) :
    ∃ r ∈ Ioo 0 δ, good S h r ∧ dissip S h.grad r < (ε*ν)^2 := by
  have pos : 0 ≤ Admission.fourCutoff (‖a‖^2) ε ν := by unfold Admission.fourCutoff; positivity
  obtain ⟨g,i,diss⟩ := budgets S hν h (pos.trans hδ.le)
  exact Admission.four (sq_nonneg _) hε hν hδ _ _ g i diss

/-- In every dimension the energy envelope bounds the product of kinetic energy
and gradient dissipation at a good time on the original path. -/
theorem energyProductStart {n : ℕ} {Ω' : Type*} [MeasurableSpace Ω'] [TopologicalSpace Ω'] (S : Space n Ω')
    {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) {a : Field S} {U : ℝ → Field S} (h : Witness S ν a U)
    {δ : ℝ} (hδ : ‖a‖^4 / (4*ε^4*ν^5) < δ) :
    ∃ r ∈ Ioo 0 δ, good S h r ∧ ‖U r‖^2 * dissip S h.grad r < (ε*ν)^4 := by
  let D := dissip S h.grad
  let F := QFA.Energy.envelope ‖a‖ ν D
  have pos : 0 < δ := lt_of_le_of_lt (by positivity) hδ
  have hi : IntervalIntegrable D volume 0 δ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le pos.le).2 (h.finiteDissipation δ pos.le)
  have hp := QFA.Energy.envelope_product_intervalIntegrable (M := ‖a‖) (ν := ν) hi
  have prod : IntegrableOn (fun t => F t * D t) (Ioo 0 δ) :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le pos.le).1 hp).mono_set Ioo_subset_Icc_self
  have eq := QFA.Energy.envelope_product_integral (M := ‖a‖) hν.ne' hi
  rw [intervalIntegral.integral_of_le pos.le] at eq
  have eq' : (∫ t in Ioo 0 δ, F t * D t) = (‖a‖^4 - (F δ)^2) / (4*ν) := by
    simpa only [MeasureTheory.integral, restrict_Ioo_eq_restrict_Ioc] using eq
  have cap : (∫ t in Ioo 0 δ, F t * D t) < δ*(ε*ν)^4 := by
    rw [eq']
    apply (div_lt_iff₀ (by positivity)).2
    have cutoff := (div_lt_iff₀ (by positivity : 0 < 4*ε^4*ν^5)).1 hδ
    nlinarith only [cutoff,sq_nonneg (F δ)]
  obtain ⟨r, hr, hg, small⟩ := Admission.good_time pos _ _ prod (budgets S hν h pos.le).1 cap
  have energy := h.energy r hr.1.le
  have le : ‖U r‖^2 ≤ F r := by
    dsimp only [F,QFA.Energy.envelope]
    rw [intervalIntegral.integral_of_le hr.1.le, ← integral_Icc_eq_integral_Ioc]
    linarith only [energy]
  exact ⟨r,hr,hg,(mul_le_mul_of_nonneg_right le (gradient_nonneg S h.grad r)).trans_lt small⟩

/-- The dissipative energy envelope gives the sharper three-dimensional
good-time cutoff on both domains. It spends the actual initial energy
budget and uses no differentiability of the weak kinetic energy. -/
theorem three_gradient_sharp {Ω' : Type*} [MeasurableSpace Ω'] [TopologicalSpace Ω'] (S : Space 3 Ω')
    {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) {a : Field S} {U : ℝ → Field S} (h : Witness S ν a U)
    {δ : ℝ} (hδ : ‖a‖^4 / (4*ε^4*ν^5) < δ) :
    ∃ r ∈ Ioo 0 δ, good S h r ∧ ‖U r‖^2 * dissip S h.grad r < (ε*ν)^4 :=
  energyProductStart S hν hε h hδ

/-- Dimension three: the physical kinetic energy times the physical
dissipation density becomes smaller than the fourth power of the threshold
at a good time on every weak path. The Fourier interpolation bound then
controls the squared critical energy whenever the weak gradient has its
Plancherel realization. -/
theorem three_gradient {Ω' : Type*} [MeasurableSpace Ω'] [TopologicalSpace Ω'] (S : Space 3 Ω')
    {ν ε : ℝ} (hν : 0<ν) (hε : 0<ε) {a : Field S} {U : ℝ → Field S} (h : Witness S ν a U)
    {δ : ℝ} (hδ : Admission.threeCutoff (‖a‖^2) ε ν < δ) :
    ∃ r ∈ Ioo 0 δ, good S h r ∧ ‖U r‖^2*dissip S h.grad r < (ε*ν)^4 := by
  apply three_gradient_sharp S hν hε h
  apply lt_of_le_of_lt _ hδ
  unfold Admission.threeCutoff
  rw [← pow_mul]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith only [mul_pos (pow_pos hε 4) (pow_pos hν 5)])

/-- In dimension two the critical norm is the kinetic L² norm. For an
initial datum below the threshold every time keeps that strict bound.
Every positive interval contains a time which is also good for restart. -/
theorem two_small {Ω' : Type*} [MeasurableSpace Ω'] [TopologicalSpace Ω'] (S : Space 2 Ω')
    {ν ε : ℝ} (hν : 0<ν) {a : Field S} {U : ℝ → Field S} (h : Witness S ν a U)
    (small : ‖a‖<ε*ν) : (∀ t, 0≤t → ‖U t‖<ε*ν) ∧
      ∀ δ, 0<δ → ∃ r ∈ Ioo 0 δ, good S h r ∧ ‖U r‖<ε*ν := by
  have sm (t : ℝ) (ht : 0≤t) : ‖U t‖<ε*ν :=
    (le_of_sq_le_sq (kinetic_le S hν h t ht) (norm_nonneg a)).trans_lt small
  refine ⟨sm,?_⟩
  intro δ hδ
  obtain ⟨r,hr,hg,-⟩ := Admission.good_time hδ (fun _ => (0:ℝ)) (good S h)
    (by exact integrableOn_zero) (budgets S hν h hδ.le).1 (by simpa using hδ : (∫ _ : ℝ in Ioo 0 δ,(0:ℝ)) < δ*1)
  exact ⟨r,hr,hg,sm r hr.1.le⟩

#print axioms good_right_trace
#print axioms two_small
#print axioms three_gradient
#print axioms three_gradient_sharp
#print axioms four_gradient
#print axioms zero_smooth
#print axioms zero_tail
end
end AttackOnStokes.Bridges.D3_QFB.EnergyPath
