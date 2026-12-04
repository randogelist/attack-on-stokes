import Spine.Bridges.O3PhysicalRestart
import Spine.Bridges.WeakTime
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Measure.OpenPos

/-! O3.3: localization of the native weak equation in time.

Use the actual compact solenoidal tests of DimensionalEnergyPath.
The missing analytic input is now regularity of the scalar test
pairings (not a shifted momentum identity). At exceptional gradient
times only a.e. integrability is required. The restart conclusion
retains the original raw velocity and weak gradient.

Source candidate; not a native work-pass receipt.
-/
namespace AttackOnStokes.Bridges.O3MomentumLocalization

open MeasureTheory Set Filter
open scoped ENNReal Interval Topology ContDiff InnerProductSpace
open D3_QFB.EnergyPath O3PhysicalRestart
noncomputable section
set_option autoImplicit false

/-- A scalar distributional derivative on a closed window recovers
the boundary difference at every time if the pairing is continuous. -/
theorem boundary_pairing {T : ℝ} (hT : 0 < T) (P F : ℝ → ℝ)
    (hP : ContinuousOn P (Icc 0 T))
    (hF : IntegrableOn F (Icc 0 T))
    (weak : WeakTime.WeakDerivativeOn T P F)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t ≤ T) :
    (∫ q in Icc r t, F q) = P t - P r := by
  have hi : IntervalIntegrable F volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hF
  have hp : IntervalIntegrable P volume 0 T :=
    hP.intervalIntegrable_of_Icc hT.le
  obtain ⟨c,hac,hae,_⟩ := WeakTime.primitive_rep hT hp hi weak
  have hcont : ContinuousOn (fun q => c + ∫ z in 0..q, F z) (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hac.continuousOn
  have eq := Measure.eqOn_of_ae_eq hae hP hcont (by
    rw [interior_Icc, closure_Ioo hT.ne] <;> exact Subset.rfl)
  have e1 := eq (show r ∈ Icc 0 T from ⟨hr,hrt.trans ht⟩)
  have e2 := eq (show t ∈ Icc 0 T from ⟨hr.trans hrt,ht⟩)
  have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr
    (hF.mono_set (Icc_subset_Icc_right (hrt.trans ht)))
  have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hrt).mpr
    (hF.mono_set (Icc_subset_Icc hr ht))
  have split := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hrt]
  linarith only [e1,e2,split]

section Physical
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] [TopologicalSpace Omega]
    (M : Space d Omega)
variable {nu : ℝ} {a : Field M} {U : ℝ → Field M}

/-- The two densities are the actual scalar pairing and the native
momentum integrand, with the original velocity and gradient. -/
def pairingDensity (u phi : Velocity (d:=d) (Ω:=Omega))
    (t : ℝ) (x : Omega) : ℝ := ⟪u t x,phi t x⟫_ℝ

def momentumDensity (nu : ℝ) (u : Velocity (d:=d) (Ω:=Omega))
    (g : Gradient (d:=d) (Ω:=Omega))
    (phi : Velocity (d:=d) (Ω:=Omega)) (t : ℝ) (x : Omega) : ℝ :=
  ⟪u t x,deriv (fun s => phi s x) t⟫_ℝ +
    (∑ i, u t x i * ⟪u t x,dx M (phi t) i x⟫_ℝ) -
    nu * (∑ i, ⟪g t i x,dx M (phi t) i x⟫_ℝ)

def pairing (u phi : Velocity (d:=d) (Ω:=Omega)) (t : ℝ) : ℝ :=
  ∫ x, pairingDensity u phi t x ∂M.μ

def work (nu : ℝ) (u : Velocity (d:=d) (Ω:=Omega))
    (g : Gradient (d:=d) (Ω:=Omega))
    (phi : Velocity (d:=d) (Ω:=Omega)) (t : ℝ) : ℝ :=
  ∫ x, momentumDensity M nu u g phi t x ∂M.μ

def timeMul (eta : ℝ → ℝ) (phi : Velocity (d:=d) (Ω:=Omega)) :
    Velocity (d:=d) (Ω:=Omega) := fun t x => eta t • phi t x

private theorem dx_timeMul (eta : ℝ → ℝ)
    (phi : Velocity (d:=d) (Ω:=Omega)) (t : ℝ) (i : Fin d) (x : Omega) :
    dx M (timeMul eta phi t) i x = eta t • dx M (phi t) i x := by
  unfold dx timeMul
  exact deriv_fun_const_smul_field _ _

/-- Scalar smooth time multipliers preserve the actual solenoidal
compact-test space. No regularity of the weak path is used. -/
theorem weakTest_timeMul {phi : Velocity (d:=d) (Ω:=Omega)}
    (hphi : weakTest M phi) {eta : ℝ → ℝ} (heta : ContDiff ℝ ∞ eta) :
    weakTest M (timeMul eta phi) := by
  refine ⟨?_,?_,?_⟩
  · exact hphi.1.smul_left (f := fun z : ℝ × Omega => eta z.1)
  · intro x
    exact (heta.comp contDiff_fst).smul (hphi.2.1 x)
  · intro t x
    simp only [dx_timeMul,PiLp.smul_apply,smul_eq_mul,← Finset.mul_sum,
      hphi.2.2 t x,mul_zero]

def shiftTest (s : ℝ) (phi : Velocity (d:=d) (Ω:=Omega)) :
    Velocity (d:=d) (Ω:=Omega) := fun t x => phi (t-s) x

/-- Translation of time preserves the same physical test class. -/
theorem weakTest_shift (s : ℝ) {phi : Velocity (d:=d) (Ω:=Omega)}
    (hphi : weakTest M phi) : weakTest M (shiftTest s phi) := by
  let e : (ℝ × Omega) ≃ₜ (ℝ × Omega) :=
    { toEquiv :=
        { toFun := fun z => (z.1-s,z.2)
          invFun := fun z => (z.1+s,z.2)
          left_inv := by intro z; simp
          right_inv := by intro z; simp }
      continuous_toFun := (continuous_fst.sub continuous_const).prodMk continuous_snd
      continuous_invFun := (continuous_fst.add continuous_const).prodMk continuous_snd }
  refine ⟨hphi.1.comp_homeomorph e,?_,?_⟩
  · intro x
    exact (hphi.2.1 x).comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd)
  · intro t x
    exact hphi.2.2 (t-s) x

private theorem time_smooth (origin : ∀ x : Omega, M.translate x 0 = x)
    {phi : Velocity (d:=d) (Ω:=Omega)} (hphi : weakTest M phi)
    (x : Omega) : ContDiff ℝ ∞ (fun t => phi t x) := by
  simpa only [origin] using (hphi.2.1 x).comp
    (contDiff_id.prodMk (contDiff_const (c := (0 : Vec d))))

private theorem density_timeMul (origin : ∀ x : Omega, M.translate x 0 = x)
    (u : Velocity (d:=d) (Ω:=Omega)) (g : Gradient (d:=d) (Ω:=Omega))
    {phi : Velocity (d:=d) (Ω:=Omega)} (hphi : weakTest M phi)
    {eta : ℝ → ℝ} (heta : ContDiff ℝ ∞ eta) (t : ℝ) (x : Omega) :
    momentumDensity M nu u g (timeMul eta phi) t x =
      deriv eta t * pairingDensity u phi t x +
        eta t * momentumDensity M nu u g phi t x := by
  have hd : deriv (fun r => timeMul eta phi r x) t =
      eta t • deriv (fun r => phi r x) t + deriv eta t • phi t x :=
    ((heta.differentiable (by simp) t).hasDerivAt.smul
      ((time_smooth M origin hphi x).differentiable (by simp) t).hasDerivAt).deriv
  unfold momentumDensity pairingDensity
  rw [hd]
  simp only [dx_timeMul,inner_add_right,real_inner_smul_right]
  have h1 : (∑ i, u t x i * (eta t * ⟪u t x,dx M (phi t) i x⟫_ℝ)) =
      eta t * ∑ i, u t x i * ⟪u t x,dx M (phi t) i x⟫_ℝ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have h2 : (∑ i, eta t * ⟪g t i x,dx M (phi t) i x⟫_ℝ) =
      eta t * ∑ i, ⟪g t i x,dx M (phi t) i x⟫_ℝ := by
    rw [Finset.mul_sum]
  rw [h1,h2]
  ring

/-- Genuine analytic test-pairing obligations, to be proved from
compact support and the native physical energy class. In particular
one does not assume the localized momentum equation or a new weak
solution. The spatial integrability assertion holds only a.e. in time. -/
structure PairingRegularity (h : Witness M nu a U) : Prop where
  continuous : ∀ phi, weakTest M phi → ContinuousOn (pairing M h.raw phi) (Ici 0)
  timeWork : ∀ phi, weakTest M phi → ∀ T : ℝ, 0 ≤ T →
    IntegrableOn (work M nu h.raw h.grad phi) (Icc 0 T)
  spatial : ∀ phi, weakTest M phi → ∀ᵐ t ∂volume.restrict (Ici 0),
    Integrable (pairingDensity h.raw phi t) M.μ ∧
    Integrable (momentumDensity M nu h.raw h.grad phi t) M.μ

/-- The actual native momentum equation gives the distributional time
derivative of its scalar compact-test pairing. Only integrability and
continuity, rather than an already localized equation, are supplied. -/
theorem pairing_weakDerivative (origin : ∀ x : Omega, M.translate x 0 = x)
    (h : Witness M nu a U) (R : PairingRegularity M h)
    {phi : Velocity (d:=d) (Ω:=Omega)} (hphi : weakTest M phi)
    {T : ℝ} (hT : 0 < T) :
    WeakTime.WeakDerivativeOn T (pairing M h.raw phi)
      (work M nu h.raw h.grad phi) := by
  intro eta he
  have hzero : eta 0 = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hz => (he.2.2 hz).1.false)
  have hm := h.equation (timeMul eta phi) (weakTest_timeMul M hphi he.1)
  change (∫ r in Ici 0, work M nu h.raw h.grad (timeMul eta phi) r) +
    (∫ x, ⟪a x,timeMul eta phi 0 x⟫_ℝ ∂M.μ) = 0 at hm
  have hinit : (∫ x, ⟪a x,timeMul eta phi 0 x⟫_ℝ ∂M.μ) = 0 := by
    simp [timeMul,hzero]
  rw [hinit,add_zero] at hm
  let f : ℝ → ℝ := fun t => deriv eta t * pairing M h.raw phi t +
    eta t * work M nu h.raw h.grad phi t
  have hae : work M nu h.raw h.grad (timeMul eta phi) =ᵐ[volume.restrict (Ici 0)] f := by
    filter_upwards [R.spatial phi hphi] with t hi
    unfold work f
    simp_rw [density_timeMul M origin h.raw h.grad hphi he.1]
    rw [integral_add (hi.1.const_mul _) (hi.2.const_mul _),
      integral_const_mul,integral_const_mul] <;> rfl
  rw [integral_congr_ae hae] at hm
  have hs : (∫ r in Ici 0, f r) = ∫ r in Icc 0 T, f r := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
      Icc_subset_Ici_self
    intro t ht
    have hn : t ∉ tsupport eta := fun hmem => ht.2 (Ioo_subset_Icc_self (he.2.2 hmem))
    have hz : eta t = 0 := image_eq_zero_of_notMem_tsupport hn
    have hd : deriv eta t = 0 := notMem_support.mp
      (fun hmem => hn (support_deriv_subset hmem))
    simp [f,hz,hd]
  rw [hs,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hT.le] at hm
  have hp := ((R.continuous phi hphi).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT.le
  have hf := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr
    (R.timeWork phi hphi T hT.le)
  have h1 : IntervalIntegrable (fun r => deriv eta r * pairing M h.raw phi r)
      volume 0 T := hp.continuousOn_mul (he.1.continuous_deriv (by simp)).continuousOn
  have h2 : IntervalIntegrable (fun r => eta r * work M nu h.raw h.grad phi r)
      volume 0 T := hf.continuousOn_mul he.1.continuous.continuousOn
  dsimp only [f] at hm
  rw [intervalIntegral.integral_add h1 h2] at hm
  simpa only [smul_eq_mul] using hm

/-- Boundary identity at arbitrary nonnegative times, with the exact
original field at both ends. -/
theorem physical_boundary (origin : ∀ x : Omega, M.translate x 0 = x)
    (h : Witness M nu a U) (R : PairingRegularity M h)
    {phi : Velocity (d:=d) (Ω:=Omega)} (hphi : weakTest M phi)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    (∫ q in Icc r t, work M nu h.raw h.grad phi q) =
      pairing M h.raw phi t - pairing M h.raw phi r := by
  have hT : 0 < t+1 := by linarith
  exact boundary_pairing hT _ _
    ((R.continuous phi hphi).mono Icc_subset_Ici_self)
    (R.timeWork phi hphi (t+1) hT.le)
    (pairing_weakDerivative M origin h R hphi hT)
    hr hrt (by linarith)

/-- Compact support in spacetime makes the late momentum work zero,
including the time derivative of the test. -/
theorem terminal_zero (h : Witness M nu a U)
    {phi : Velocity (d:=d) (Ω:=Omega)} (hphi : weakTest M phi)
    (s : ℝ) : ∃ T : ℝ, s < T ∧ 0 < T ∧
      ∀ t, T ≤ t → pairing M h.raw phi t = 0 ∧
        work M nu h.raw h.grad phi t = 0 := by
  have hc : IsCompact (tsupport (Function.uncurry phi)) := hphi.1
  obtain ⟨B,hB⟩ := (hc.image continuous_fst).bddAbove
  have hz (t : ℝ) (x : Omega) (ht : B < t) : phi t x = 0 := by
    by_contra hn
    have hk : (t,x) ∈ tsupport (Function.uncurry phi) :=
      subset_tsupport _ hn
    exact (not_le_of_gt ht) (hB (mem_image_of_mem Prod.fst hk))
  let T := max (max B s) 0 + 1
  have hBT : B < T := by dsimp [T]; linarith [le_max_left B s,
    le_max_left (max B s) (0:ℝ)]
  have hsT : s < T := by dsimp [T]; linarith [le_max_right B s,
    le_max_left (max B s) (0:ℝ)]
  have h0T : 0 < T := by dsimp [T]; linarith [le_max_right (max B s) (0:ℝ)]
  refine ⟨T,hsT,h0T,?_⟩
  intro t ht
  have hsp : phi t = 0 := funext fun x => hz t x (hBT.trans_le ht)
  have hd (x : Omega) : deriv (fun r => phi r x) t = 0 := by
    apply notMem_support.mp
    intro hm
    have sub : tsupport (fun r => phi r x) ⊆ Iic B :=
      closure_minimal (fun r hr => le_of_not_gt (fun hlt => hr (hz r x hlt))) isClosed_Iic
    exact (not_le_of_gt (hBT.trans_le ht)) (sub (support_deriv_subset hm))
  constructor
  · simp [pairing,pairingDensity,hsp]
  · simp [work,momentumDensity,hd,hsp,dx]

/-- Time translation of the actual weak equation, under test-pairing
regularity. This removes ShiftedEquation as a free hypothesis once the
compact-test regularity input has been proved in the native domain. -/
theorem shiftedEquation_of_regular_pairings
    (origin : ∀ x : Omega, M.translate x 0 = x)
    (h : Witness M nu a U) (R : PairingRegularity M h)
    {s : ℝ} (hs : 0 ≤ s) : ShiftedEquation M h s := by
  intro phi hphi
  let psi := shiftTest s phi
  have hpsi : weakTest M psi := weakTest_shift M s hphi
  obtain ⟨T,hst,_,hterm⟩ := terminal_zero M h hpsi s
  have hb := physical_boundary M origin h R hpsi hs hst.le
  rw [(hterm T le_rfl).1,zero_sub] at hb
  have hcut : (∫ r in Ici s, work M nu h.raw h.grad psi r) =
      ∫ r in Icc s T, work M nu h.raw h.grad psi r := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
      Icc_subset_Ici_self
    intro r hr
    have htr : T ≤ r := le_of_lt (lt_of_not_ge (fun hh => hr.2 ⟨hr.1,hh⟩))
    exact (hterm r htr).2
  have hpre : (fun t : ℝ => t+s) ⁻¹' Ici s = Ici 0 := by
    ext t
    simp only [mem_preimage,mem_Ici]
    constructor <;> intro ht <;> linarith
  have mp := (measurePreserving_add_right (volume : Measure ℝ) s).restrict_preimage
    (s := Ici s) measurableSet_Ici
  rw [hpre] at mp
  let e : ℝ ≃ᵐ ℝ :=
    { toEquiv :=
        { toFun := fun r => r+s
          invFun := fun t => t-s
          left_inv := by intro r; dsimp; ring
          right_inv := by intro t; dsimp; ring }
      measurable_toFun := measurable_id.add_const s
      measurable_invFun := measurable_id.sub_const s }
  have hw : (∫ r in Ici 0, work M nu (fun t => h.raw (t+s))
      (fun t => h.grad (t+s)) phi r) =
      ∫ r in Ici s, work M nu h.raw h.grad psi r := by
    calc
      _ = ∫ r in Ici 0, work M nu h.raw h.grad psi (r+s) := by
        apply integral_congr
        intro r
        unfold work momentumDensity psi shiftTest
        simp only [deriv_comp_sub_const,add_sub_cancel_right]
      _ = _ := mp.integral_comp e.measurableEmbedding _
  have hp : pairing M h.raw psi s = ∫ x, ⟪U s x,phi 0 x⟫_ℝ ∂M.μ := by
    unfold pairing pairingDensity psi shiftTest
    apply integral_congr_ae
    filter_upwards [h.represents s hs] with x hx
    rw [← hx,sub_self]
  change (∫ r in Ici 0, work M nu (fun t => h.raw (t+s))
    (fun t => h.grad (t+s)) phi r) +
      (∫ x, ⟪U s x,phi 0 x⟫_ℝ ∂M.μ) = 0
  rw [hw,hcut,hb,← hp,neg_add_cancel]

/-- Receiver for the existing witness transport theorem. -/
theorem restart_of_regular_pairings [SFinite M.μ]
    (origin : ∀ x : Omega, M.translate x 0 = x)
    (h : Witness M nu a U) (R : PairingRegularity M h)
    (hnu : 0 < nu) {s : ℝ} (hs : 0 ≤ s) (hE : EnergyStart M h s) :
    ∃ h' : Witness M nu (U s) (fun t => U (t+s)),
      h'.grad = fun t => h.grad (t+s) :=
  ⟨shiftWitness M h hnu hs hE
    (shiftedEquation_of_regular_pairings M origin h R hs),rfl⟩

end Physical
#check @boundary_pairing
#check @shiftedEquation_of_regular_pairings
#check @restart_of_regular_pairings
end
end AttackOnStokes.Bridges.O3MomentumLocalization
