import Spine.Bridges.O3MomentumLocalization
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.L2Space

/-! Compact-test estimates for the O3 physical momentum boundary.

The remaining geometric inputs are ordinary properties of a smooth compact
test: an L²-continuous trace, L² spatial and time derivatives, uniformly
bounded derivative norms on compact time slabs, and measurable derivatives.
No localized weak equation is assumed. The actual original energy path
supplies every velocity and gradient bound.

Uncompiled candidate.
-/
namespace AttackOnStokes.Bridges.O3CompactPairingBounds
open MeasureTheory Set Filter
open scoped ENNReal Interval Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath O3MomentumLocalization
noncomputable section
set_option autoImplicit false

theorem weak_strong_pairing {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {I : Set ℝ} (u v : ℝ → E) (K : ℝ)
    (hu : ∀ b : E, ContinuousOn (fun t => ⟪u t,b⟫_ℝ) I)
    (bound : ∀ t ∈ I, ‖u t‖ ≤ K)
    (hv : ContinuousOn v I) :
    ContinuousOn (fun t => ⟪u t,v t⟫_ℝ) I := by
  intro t ht
  have h1 : Tendsto (fun r => v r-v t) (𝓝[I] t) (𝓝 (0 : E)) := by
    simpa only [sub_self] using (hv t ht).sub tendsto_const_nhds
  have h2 : Tendsto (fun r => K * ‖v r-v t‖) (𝓝[I] t) (𝓝 0) := by
    simpa only [norm_zero,mul_zero] using tendsto_const_nhds.mul h1.norm
  have h3 : Tendsto (fun r => ⟪u r,v r-v t⟫_ℝ) (𝓝[I] t) (𝓝 0) := by
    apply squeeze_zero_norm' _ h2
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (bound r hr) (norm_nonneg _))
  have h4 : Tendsto (fun r => ⟪u r,v t⟫_ℝ) (𝓝[I] t) (𝓝 ⟪u t,v t⟫_ℝ) :=
    hu (v t) t ht
  simpa only [inner_sub_right,sub_add_cancel,zero_add] using h3.add h4

section Physical
variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] [TopologicalSpace Omega]
    (M : Space d Omega)
variable {nu : ℝ} {a : Field M} {U : ℝ → Field M}

private theorem energy_norm (h : Witness M nu a U) (hnu : 0 < nu)
    {t : ℝ} (ht : 0 ≤ t) : ‖U t‖ ≤ ‖a‖ := by
  have hn : 0 ≤ ∫ r in Icc 0 t, dissip M h.grad r :=
    integral_nonneg (fun _ => integral_nonneg
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hh : ‖U t‖^2 ≤ ‖a‖^2 := by
    linarith only [h.energy t ht, mul_nonneg (show 0 ≤ 2*nu by positivity) hn]
  nlinarith only [hh,norm_nonneg (U t),norm_nonneg a]

private theorem raw_mem (h : Witness M nu a U) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (h.raw t) 2 M.μ := (Lp.memLp (U t)).ae_eq (h.represents t ht)

theorem pairing_continuous (h : Witness M nu a U) (hnu : 0 < nu)
    (phi : Velocity (d:=d) (Ω:=Omega)) (v : ℝ → Field M)
    (hv : ContinuousOn v (Ici 0))
    (rep : ∀ t, 0 ≤ t → (fun x => v t x) =ᵐ[M.μ] phi t) :
    ContinuousOn (pairing M h.raw phi) (Ici 0) := by
  have H := weak_strong_pairing U v ‖a‖ h.weakContinuous
    (fun t ht => energy_norm M h hnu ht) hv
  apply H.congr
  intro t ht
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.represents t ht,rep t ht] with x hx hy
  simp only [pairingDensity,← hx,← hy]

private theorem inner_mem {b c : Omega → Vec d}
    (hb : MemLp b 2 M.μ) (hc : MemLp c 2 M.μ) :
    Integrable (fun x => ⟪b x,c x⟫_ℝ) M.μ :=
  (hb.norm.integrable_mul hc.norm).mono'
    (hb.aestronglyMeasurable.inner hc.aestronglyMeasurable)
    (.of_forall fun x => norm_inner_le_norm _ _)

private theorem inner_sq (b c : Vec d) :
    ‖⟪b,c⟫_ℝ‖ ≤ ‖b‖^2 + ‖c‖^2 :=
  (norm_inner_le_norm _ _).trans (by nlinarith only [sq_nonneg (‖b‖-‖c‖),
    sq_nonneg ‖b‖,sq_nonneg ‖c‖])

private theorem transport_sq (b c : Vec d) (i : Fin d) {K : ℝ}
    (hc : ‖c‖ ≤ K) :
    ‖b i * ⟪b,c⟫_ℝ‖ ≤ K * ‖b‖^2 := by
  calc
    _ = ‖b i‖ * ‖⟪b,c⟫_ℝ‖ := norm_mul _ _
    _ ≤ ‖b‖ * (‖b‖ * K) := mul_le_mul (PiLp.norm_apply_le b i)
      ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _)
    _ = _ := by ring

/-- All three terms of the physical momentum density are genuinely integrable
on every good spatial slice. The finite-dimensional sum is not totalized. -/
theorem spatial_integrability (h : Witness M nu a U)
    (phi : Velocity (d:=d) (Ω:=Omega)) {t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ i, MemLp (h.grad t i) 2 M.μ)
    (hp : MemLp (phi t) 2 M.μ)
    (hd : MemLp (fun x => deriv (fun s => phi s x) t) 2 M.μ)
    (hs : ∀ i, MemLp (fun x => dx M (phi t) i x) 2 M.μ)
    (K : ℝ) (hb : ∀ i x, ‖dx M (phi t) i x‖ ≤ K) :
    Integrable (pairingDensity h.raw phi t) M.μ ∧
      Integrable (momentumDensity M nu h.raw h.grad phi t) M.μ := by
  have hu := raw_mem M h ht
  have hconv (i : Fin d) :
      Integrable (fun x => h.raw t x i * ⟪h.raw t x,dx M (phi t) i x⟫_ℝ) M.μ := by
    have hi := (hu.integrable_norm_pow (p:=2) (by decide)).const_mul K
    apply hi.mono'
      (((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
        hu.aestronglyMeasurable).mul
          (hu.aestronglyMeasurable.inner (hs i).aestronglyMeasurable))
    exact .of_forall fun x => transport_sq (h.raw t x) (dx M (phi t) i x) i (hb i x)
  have hc := integrable_finsetSum Finset.univ (fun i _ => hconv i)
  have hv := integrable_finsetSum Finset.univ
    (fun i _ => inner_mem M (hg i) (hs i))
  refine ⟨inner_mem M hu hp,?_⟩
  exact ((inner_mem M hu hd).add hc).sub (hv.const_mul nu)

/-- Pointwise domination by ordinary kinetic and gradient energies,
valid in every finite dimension. -/
theorem density_bound (nu : ℝ) (hnu : 0 ≤ nu)
    (u : Velocity (d:=d) (Ω:=Omega)) (g : Gradient (d:=d) (Ω:=Omega))
    (phi : Velocity (d:=d) (Ω:=Omega)) (t : ℝ) (x : Omega) (K : ℝ)
    (hb : ∀ i, ‖dx M (phi t) i x‖ ≤ K) :
    ‖momentumDensity M nu u g phi t x‖ ≤
      (1+(d:ℝ)*K)*‖u t x‖^2 +
      ‖deriv (fun r => phi r x) t‖^2 +
      nu*(∑ i, ‖g t i x‖^2) +
      nu*(∑ i, ‖dx M (phi t) i x‖^2) := by
  let A := ⟪u t x,deriv (fun r => phi r x) t⟫_ℝ
  let B := ∑ i, u t x i * ⟪u t x,dx M (phi t) i x⟫_ℝ
  let C := ∑ i, ⟪g t i x,dx M (phi t) i x⟫_ℝ
  have ha : ‖A‖ ≤ ‖u t x‖^2 + ‖deriv (fun r => phi r x) t‖^2 :=
    inner_sq _ _
  have hb' : ‖B‖ ≤ (d:ℝ)*K*‖u t x‖^2 := by
    calc
      _ ≤ ∑ i, ‖u t x i * ⟪u t x,dx M (phi t) i x⟫_ℝ‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _ : Fin d, K * ‖u t x‖^2 :=
        Finset.sum_le_sum (fun i _ => transport_sq _ _ i (hb i))
      _ = _ := by simp [mul_assoc]
  have hc : ‖C‖ ≤ (∑ i, ‖g t i x‖^2) + ∑ i, ‖dx M (phi t) i x‖^2 := by
    calc
      _ ≤ ∑ i, ‖⟪g t i x,dx M (phi t) i x⟫_ℝ‖ := norm_sum_le _ _
      _ ≤ ∑ i, (‖g t i x‖^2+‖dx M (phi t) i x‖^2) :=
        Finset.sum_le_sum (fun i _ => inner_sq _ _)
      _ = _ := Finset.sum_add_distrib
  have htri : ‖A+B-nu*C‖ ≤ ‖A‖+‖B‖+nu*‖C‖ := by
    calc
      _ ≤ ‖A+B‖+‖nu*C‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_mul,Real.norm_of_nonneg hnu]
                  exact add_le_add_right (norm_add_le _ _) _
  change ‖A+B-nu*C‖ ≤ _
  nlinarith only [htri,ha,hb',mul_le_mul_of_nonneg_left hc hnu]

/-- The spatial kinetic energy read from the original L² representative. -/
theorem raw_energy (h : Witness M nu a U) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, ‖h.raw t x‖^2 ∂M.μ) = ‖U t‖^2 := by
  calc
    _ = ∫ x, ⟪U t x,U t x⟫_ℝ ∂M.μ := by
      apply integral_congr_ae
      filter_upwards [h.represents t ht] with x hx
      rw [hx,real_inner_self_eq_norm_sq]
    _ = ⟪U t,U t⟫_ℝ := (MeasureTheory.L2.inner_def _ _).symm
    _ = _ := real_inner_self_eq_norm_sq _

/-- Once the ordinary compact-test derivative norms have been bounded,
there is an explicit integrable scalar majorant for the time work.
The estimate needs no Serrin bound or extra regularity of the weak path. -/
theorem work_bound (h : Witness M nu a U) (hnu : 0 < nu)
    (phi : Velocity (d:=d) (Ω:=Omega)) {t : ℝ} (ht : 0 ≤ t)
    (hg : ∀ i, MemLp (h.grad t i) 2 M.μ)
    (hp : MemLp (phi t) 2 M.μ)
    (hd : MemLp (fun x => deriv (fun s => phi s x) t) 2 M.μ)
    (hs : ∀ i, MemLp (fun x => dx M (phi t) i x) 2 M.μ)
    {K : ℝ} (hK : 0 ≤ K) (hb : ∀ i x, ‖dx M (phi t) i x‖ ≤ K)
    (hdt : (∫ x, ‖deriv (fun s => phi s x) t‖^2 ∂M.μ) ≤ K)
    (hdx : ∀ i, (∫ x, ‖dx M (phi t) i x‖^2 ∂M.μ) ≤ K) :
    ‖work M nu h.raw h.grad phi t‖ ≤
      (1+(d:ℝ)*K)*‖a‖^2 + K + nu*dissip M h.grad t + nu*(d:ℝ)*K := by
  have hu := (raw_mem M h ht).integrable_norm_pow (p:=2) (by decide)
  have hdtInt := hd.integrable_norm_pow (p:=2) (by decide)
  have hgInt := integrable_finsetSum Finset.univ (fun i _ =>
    (hg i).integrable_norm_pow (p:=2) (by decide))
  have hsInt := integrable_finsetSum Finset.univ (fun i _ =>
    (hs i).integrable_norm_pow (p:=2) (by decide))
  have hmajor := (((hu.const_mul (1+(d:ℝ)*K)).add hdtInt).add
    (hgInt.const_mul nu)).add (hsInt.const_mul nu)
  have hm := (spatial_integrability M h phi ht hg hp hd hs K hb).2
  have hS : (∫ x, ∑ i, ‖dx M (phi t) i x‖^2 ∂M.μ) ≤ (d:ℝ)*K := by
    rw [integral_finsetSum Finset.univ (fun i _ =>
      (hs i).integrable_norm_pow (p:=2) (by decide))]
    calc
      _ ≤ ∑ _ : Fin d, K := Finset.sum_le_sum (fun i _ => hdx i)
      _ = _ := by simp
  have hvel : ‖U t‖^2 ≤ ‖a‖^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (energy_norm M h hnu ht) 2
  calc
    _ ≤ ∫ x, ‖momentumDensity M nu h.raw h.grad phi t x‖ ∂M.μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, ((1+(d:ℝ)*K)*‖h.raw t x‖^2 +
      ‖deriv (fun r => phi r x) t‖^2 +
      nu*(∑ i, ‖h.grad t i x‖^2) +
      nu*(∑ i, ‖dx M (phi t) i x‖^2)) ∂M.μ :=
      integral_mono_ae hm.norm hmajor (.of_forall fun x =>
        density_bound M nu hnu.le h.raw h.grad phi t x K (fun i => hb i x))
    _ = (1+(d:ℝ)*K)*‖U t‖^2 +
      (∫ x, ‖deriv (fun r => phi r x) t‖^2 ∂M.μ) +
      nu*dissip M h.grad t +
      nu*(∫ x, ∑ i, ‖dx M (phi t) i x‖^2 ∂M.μ) := by
      rw [integral_add (((hu.const_mul _).add hdtInt).add (hgInt.const_mul _))
        (hsInt.const_mul _),
        integral_add ((hu.const_mul _).add hdtInt) (hgInt.const_mul _),
        integral_add (hu.const_mul _) hdtInt,
        integral_const_mul,integral_const_mul,integral_const_mul,raw_energy M h ht] <;> rfl
    _ ≤ _ := by
      have hcoef : 0 ≤ 1+(d:ℝ)*K := by positivity
      linarith only [mul_le_mul_of_nonneg_left hvel hcoef,hdt,
        mul_le_mul_of_nonneg_left hS hnu.le]

/-- The integrability of the work over a finite physical time interval follows
from its measurable integrand and the compact-test slice bounds. -/
theorem timeWork_integrable (h : Witness M nu a U) (hnu : 0 < nu)
    (phi : Velocity (d:=d) (Ω:=Omega)) {T K : ℝ} (hT : 0 ≤ T) (hK : 0 ≤ K)
    (hwork : AEStronglyMeasurable (work M nu h.raw h.grad phi)
      (volume.restrict (Icc 0 T)))
    (test : ∀ t ∈ Icc 0 T,
      MemLp (phi t) 2 M.μ ∧
      MemLp (fun x => deriv (fun s => phi s x) t) 2 M.μ ∧
      (∀ i, MemLp (fun x => dx M (phi t) i x) 2 M.μ) ∧
      (∀ i x, ‖dx M (phi t) i x‖ ≤ K) ∧
      (∫ x, ‖deriv (fun s => phi s x) t‖^2 ∂M.μ) ≤ K ∧
      (∀ i, (∫ x, ‖dx M (phi t) i x‖^2 ∂M.μ) ≤ K)) :
    IntegrableOn (work M nu h.raw h.grad phi) (Icc 0 T) := by
  let C : ℝ := (1+(d:ℝ)*K)*‖a‖^2 + K + nu*(d:ℝ)*K
  have hc : IntegrableOn (fun _ : ℝ => C) (Icc 0 T) := integrableOn_const (by simp)
  have hi := hc.add ((h.finiteDissipation T hT).const_mul nu)
  apply hi.mono' hwork
  have hg := ae_mono (Measure.restrict_mono Icc_subset_Ici_self le_rfl) h.gradient
  filter_upwards [hg,ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=T))]
    with t ht htI
  obtain ⟨hp,hd,hs,hb,hdt,hdx⟩ := test t htI
  have H := work_bound M h hnu phi htI.1 ht.1 hp hd hs hK hb hdt hdx
  dsimp only [C]
  linarith only [H]

/-- Only geometric compact-test bounds and measurability remain.
The time work is not assumed integrable, nor is a localized momentum
identity assumed. The fields below are verified separately on each domain. -/
structure CompactTestInputs (h : Witness M nu a U) : Prop where
  trace : ∀ phi : Velocity (d:=d) (Ω:=Omega), weakTest M phi →
    ∃ v : ℝ → Field M, ContinuousOn v (Ici 0) ∧
      ∀ t, 0 ≤ t → (fun x => v t x) =ᵐ[M.μ] phi t
  slab : ∀ phi : Velocity (d:=d) (Ω:=Omega), weakTest M phi →
    ∀ T : ℝ, 0 ≤ T → ∃ K : ℝ, 0 ≤ K ∧
      ∀ t ∈ Icc 0 T,
        MemLp (phi t) 2 M.μ ∧
        MemLp (fun x => deriv (fun s => phi s x) t) 2 M.μ ∧
        (∀ i, MemLp (fun x => dx M (phi t) i x) 2 M.μ) ∧
        (∀ i x, ‖dx M (phi t) i x‖ ≤ K) ∧
        (∫ x, ‖deriv (fun s => phi s x) t‖^2 ∂M.μ) ≤ K ∧
        (∀ i, (∫ x, ‖dx M (phi t) i x‖^2 ∂M.μ) ≤ K)
  measurableWork : ∀ phi : Velocity (d:=d) (Ω:=Omega), weakTest M phi →
    ∀ T : ℝ, 0 ≤ T →
      AEStronglyMeasurable (work M nu h.raw h.grad phi)
        (volume.restrict (Icc 0 T))

theorem regular_pairings_of_test_bounds (h : Witness M nu a U)
    (hnu : 0 < nu) (B : CompactTestInputs M h) :
    PairingRegularity M h := by
  constructor
  · intro phi hphi
    obtain ⟨v,hv,rep⟩ := B.trace phi hphi
    exact pairing_continuous M h hnu phi v hv rep
  · intro phi hphi T hT
    obtain ⟨K,hK,bounds⟩ := B.slab phi hphi T hT
    exact timeWork_integrable M h hnu phi hT hK
      (B.measurableWork phi hphi T hT) bounds
  · intro phi hphi
    filter_upwards [h.gradient,ae_restrict_mem (μ:=volume)
      (measurableSet_Ici (a:= (0:ℝ)))] with t hg ht
    obtain ⟨K,_,bounds⟩ := B.slab phi hphi t ht
    obtain ⟨hp,hd,hs,hb,_,_⟩ := bounds t ⟨ht,le_rfl⟩
    exact spatial_integrability M h phi ht hg.1 hp hd hs K hb

theorem restart_from_compact_tests [SFinite M.μ]
    (origin : ∀ x : Omega, M.translate x 0 = x)
    (h : Witness M nu a U) (hnu : 0 < nu) (B : CompactTestInputs M h)
    {s : ℝ} (hs : 0 ≤ s)
    (hE : O3PhysicalRestart.EnergyStart M h s) :
    ∃ h' : Witness M nu (U s) (fun t => U (t+s)),
      h'.grad = fun t => h.grad (t+s) :=
  restart_of_regular_pairings M origin h
    (regular_pairings_of_test_bounds M h hnu B) hnu hs hE

end Physical
#check @restart_from_compact_tests
#check @regular_pairings_of_test_bounds
#check @pairing_continuous
#check @spatial_integrability
#check @work_bound
#check @timeWork_integrable
end
end AttackOnStokes.Bridges.O3CompactPairingBounds
