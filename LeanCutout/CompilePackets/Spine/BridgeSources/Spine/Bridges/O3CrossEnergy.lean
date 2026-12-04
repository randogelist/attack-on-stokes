import Spine.Bridges.O3SerrinAbsorption
import Spine.Bridges.O3TestRealization

/-!
# O3.4: physical cross-energy reduction

Every error quantity refers to the original native energy witnesses.
The reference has its own kinetic energy equality. The comparison
requires an exact cross-test identity and the spatial Serrin bound;
neither is obtained merely from the uniqueness of a critical graph.

This source derives the relative energy inequality, its time
integrability, and the zero-data Volterra consequence. The spatial
work is not replaced by an arbitrary scalar function.

Uncompiled candidate, not an O3 closure receipt.
-/
namespace AttackOnStokes.Bridges.O3CrossEnergy
open MeasureTheory Set Filter Function
open scoped ENNReal Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath

noncomputable section
set_option autoImplicit false

private theorem sum_meas {A J : Type*} [MeasurableSpace A]
    {mu : Measure A} (f : J → A → ℝ)
    (h : ∀ i, AEStronglyMeasurable (f i) mu) (s : Finset J) :
    AEStronglyMeasurable (fun x => ∑ i ∈ s, f i x) mu := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : A => (0:ℝ)) mu)
  | insert i s hi ih =>
      simpa only [Finset.sum_insert hi] using (h i).add ih

variable {d : ℕ} {Omega : Type*} [MeasurableSpace Omega] [TopologicalSpace Omega]
    (M : Space d Omega)
variable {nu : ℝ} {a : Field M} {U V : ℝ → Field M}

/-- The cross term of the two actual weak gradients. -/
def gradientCross (g h : Gradient (d:=d) (Ω:=Omega)) (t : ℝ) : ℝ :=
  ∫ x, ∑ i, ⟪g t i x,h t i x⟫_ℝ ∂M.μ

def gradientGap (g h : Gradient (d:=d) (Ω:=Omega)) (t : ℝ) : ℝ :=
  dissip M (fun r i x => g r i x-h r i x) t

theorem gradientGap_nonneg (g h : Gradient (d:=d) (Ω:=Omega)) (t : ℝ) :
    0 ≤ gradientGap M g h t :=
  integral_nonneg (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem inner_integrable {g h : Omega → Vec d}
    (hg : MemLp g 2 M.μ) (hh : MemLp h 2 M.μ) :
    Integrable (fun x => ⟪g x,h x⟫_ℝ) M.μ :=
  (hg.norm.integrable_mul hh.norm).mono'
    (hg.aestronglyMeasurable.inner hh.aestronglyMeasurable)
    (.of_forall fun x => norm_inner_le_norm _ _)

private theorem inner_bound (x y : Vec d) :
    ‖⟪x,y⟫_ℝ‖ ≤ ‖x‖^2 + ‖y‖^2 :=
  (norm_inner_le_norm x y).trans
    (by nlinarith only [sq_nonneg (‖x‖-‖y‖),sq_nonneg ‖x‖,sq_nonneg ‖y‖])

/-- Exact gradient polarization with genuine L² spatial integrals. -/
theorem spatial_polarization
    (g h : Gradient (d:=d) (Ω:=Omega)) (t : ℝ)
    (hg : ∀ i, MemLp (g t i) 2 M.μ) (hh : ∀ i, MemLp (h t i) 2 M.μ) :
    gradientGap M g h t =
      dissip M g t + dissip M h t - 2*gradientCross M g h t := by
  have ig := integrable_finsetSum Finset.univ (fun i _ =>
    (hg i).integrable_norm_pow (p:=2) (by decide))
  have ih := integrable_finsetSum Finset.univ (fun i _ =>
    (hh i).integrable_norm_pow (p:=2) (by decide))
  have ic := integrable_finsetSum Finset.univ (fun i _ => inner_integrable M (hg i) (hh i))
  unfold gradientGap dissip gradientCross
  calc
    _ = ∫ x, ((∑ i, ‖g t i x‖^2)+(∑ i, ‖h t i x‖^2)) -
        2*(∑ i, ⟪g t i x,h t i x⟫_ℝ) ∂M.μ := by
      apply integral_congr_ae
      filter_upwards with x
      calc
        _ = ∑ i, (‖g t i x‖^2+‖h t i x‖^2-2*⟪g t i x,h t i x⟫_ℝ) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [norm_sub_sq_real]
          ring
        _ = _ := by
          simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
    _ = _ := by
      rw [integral_sub (ig.add ih) (ic.const_mul 2),
        integral_add ig ih,integral_const_mul]

/-- The cross gradient work is controlled by the original kinetic
dissipation of the two supplied paths. -/
theorem spatial_cross_bound
    (g h : Gradient (d:=d) (Ω:=Omega)) (t : ℝ)
    (hg : ∀ i, MemLp (g t i) 2 M.μ) (hh : ∀ i, MemLp (h t i) 2 M.μ) :
    ‖gradientCross M g h t‖ ≤ dissip M g t+dissip M h t := by
  have ig := integrable_finsetSum Finset.univ (fun i _ =>
    (hg i).integrable_norm_pow (p:=2) (by decide))
  have ih := integrable_finsetSum Finset.univ (fun i _ =>
    (hh i).integrable_norm_pow (p:=2) (by decide))
  have ic := integrable_finsetSum Finset.univ (fun i _ => inner_integrable M (hg i) (hh i))
  unfold gradientCross dissip
  calc
    _ ≤ ∫ x, ‖∑ i, ⟪g t i x,h t i x⟫_ℝ‖ ∂M.μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x, (∑ i, ‖g t i x‖^2)+(∑ i, ‖h t i x‖^2) ∂M.μ := by
      apply integral_mono_ae ic.norm (ig.add ih)
      filter_upwards with x
      calc
        _ ≤ ∑ i, ‖⟪g t i x,h t i x⟫_ℝ‖ := norm_sum_le _ _
        _ ≤ ∑ i, (‖g t i x‖^2+‖h t i x‖^2) :=
          Finset.sum_le_sum (fun i _ => inner_bound _ _)
        _ = _ := Finset.sum_add_distrib
    _ = _ := integral_add ig ih

section Time
variable [SFinite M.μ]
variable (h : Witness M nu a U) (v : Witness M nu a V)

theorem cross_measurable :
    AEStronglyMeasurable (gradientCross M h.grad v.grad)
      (volume.restrict (Ici 0)) := by
  have hm := sum_meas
    (fun i (z : ℝ × Omega) => ⟪h.grad z.1 i z.2,v.grad z.1 i z.2⟫_ℝ)
    (fun i => (h.measurableGrad i).inner (v.measurableGrad i)) Finset.univ
  exact hm.integral_prod_right'

theorem cross_integrable {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (gradientCross M h.grad v.grad) (Icc 0 T) := by
  have sub : volume.restrict (Icc 0 T) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono Icc_subset_Ici_self le_rfl
  apply ((h.finiteDissipation T hT).add (v.finiteDissipation T hT)).mono'
    ((cross_measurable M h v).mono_measure sub)
  filter_upwards [ae_mono sub h.gradient,ae_mono sub v.gradient] with r hr hv
  exact spatial_cross_bound M h.grad v.grad r hr.1 hv.1

theorem gap_integrable {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (gradientGap M h.grad v.grad) (Icc 0 T) := by
  have sub : volume.restrict (Icc 0 T) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono Icc_subset_Ici_self le_rfl
  have hi := ((h.finiteDissipation T hT).add (v.finiteDissipation T hT)).sub
    ((cross_integrable M h v hT).const_mul 2)
  apply hi.congr
  filter_upwards [ae_mono sub h.gradient,ae_mono sub v.gradient] with r hr hv
  exact (spatial_polarization M h.grad v.grad r hr.1 hv.1).symm

theorem gap_integral {T : ℝ} (hT : 0 ≤ T) :
    (∫ r in Icc 0 T, gradientGap M h.grad v.grad r) =
      (∫ r in Icc 0 T, dissip M h.grad r) +
      (∫ r in Icc 0 T, dissip M v.grad r) -
      2*(∫ r in Icc 0 T, gradientCross M h.grad v.grad r) := by
  have sub : volume.restrict (Icc 0 T) ≤ volume.restrict (Ici 0) :=
    Measure.restrict_mono Icc_subset_Ici_self le_rfl
  have h1 := h.finiteDissipation T hT
  have h2 := v.finiteDissipation T hT
  have h3 := cross_integrable M h v hT
  calc
    _ = ∫ r in Icc 0 T, (dissip M h.grad r+dissip M v.grad r) -
        2*gradientCross M h.grad v.grad r := by
      apply integral_congr_ae
      filter_upwards [ae_mono sub h.gradient,ae_mono sub v.gradient] with r hr hv
      exact spatial_polarization M h.grad v.grad r hr.1 hv.1
    _ = _ := by
      rw [integral_sub (h1.add h2) (h3.const_mul 2),
        integral_add h1 h2,integral_const_mul]

/-- Original raw representatives give the measurable L² error. -/
theorem error_measurable :
    AEStronglyMeasurable (fun t => ‖U t-V t‖^2) (volume.restrict (Ici 0)) := by
  have hm : AEStronglyMeasurable
      (fun z : ℝ × Omega => ‖h.raw z.1 z.2-v.raw z.1 z.2‖^2)
      ((volume.restrict (Ici 0)).prod M.μ) :=
    (h.measurableRaw.sub v.measurableRaw).norm.pow 2
  apply hm.integral_prod_right'.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ici (a:=(0:ℝ)))] with t ht
  symm
  rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (U t) (V t),h.represents t ht,v.represents t ht]
    with x hsub hu hv
  rw [hsub,hu,hv,real_inner_self_eq_norm_sq]

private theorem energy_norm (hnu : 0 < nu) {t : ℝ} (ht : 0 ≤ t) :
    ‖U t‖ ≤ ‖a‖ := by
  have hpos : 0 ≤ ∫ r in Icc 0 t, dissip M h.grad r :=
    integral_nonneg (fun _ => integral_nonneg
      (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have e : ‖U t‖^2 ≤ ‖a‖^2 := by
    linarith only [h.energy t ht,mul_nonneg (show 0 ≤ 2*nu by positivity) hpos]
  nlinarith only [e,norm_nonneg (U t),norm_nonneg a]

theorem error_bound (hnu : 0 < nu) {t : ℝ} (ht : 0 ≤ t) :
    ‖U t-V t‖^2 ≤ 4*‖a‖^2 := by
  have hb : ‖U t-V t‖ ≤ ‖a‖+‖a‖ :=
    (norm_sub_le _ _).trans (add_le_add (energy_norm M h hnu ht) (energy_norm M v hnu ht))
  calc
    _ ≤ (‖a‖+‖a‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := by ring

/-- The signed work I = integral (w · nabla)w · v, with the original
gradients of both physical paths, not a separately chosen forcing. -/
def relativeDensity (t : ℝ) (x : Omega) : ℝ :=
  ∑ i, (h.raw t x-v.raw t x) i *
    ⟪h.grad t i x-v.grad t i x,v.raw t x⟫_ℝ

def relativeWork (t : ℝ) : ℝ := ∫ x, relativeDensity M h v t x ∂M.μ

theorem work_measurable :
    AEStronglyMeasurable (relativeWork M h v) (volume.restrict (Ici 0)) := by
  let mu := (volume.restrict (Ici (0:ℝ))).prod M.μ
  have hw : AEStronglyMeasurable (fun z : ℝ × Omega => h.raw z.1 z.2-v.raw z.1 z.2) mu :=
    h.measurableRaw.sub v.measurableRaw
  have hi (i : Fin d) : AEStronglyMeasurable (fun z : ℝ × Omega =>
      (h.raw z.1 z.2-v.raw z.1 z.2) i *
        ⟪h.grad z.1 i z.2-v.grad z.1 i z.2,v.raw z.1 z.2⟫_ℝ) mu :=
    ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hw).mul
      (((h.measurableGrad i).sub (v.measurableGrad i)).inner v.measurableRaw)
  have hm := sum_meas _ hi Finset.univ
  exact hm.integral_prod_right'

/-- The exact cross-test identity to obtain by admissible compact
solenoidal approximation. It is not the relative-energy conclusion. -/
def CrossIdentity : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ⟪U t,V t⟫_ℝ = ‖a‖^2 -
      (∫ r in Icc 0 t, relativeWork M h v r) -
      2*nu*(∫ r in Icc 0 t, gradientCross M h.grad v.grad r)

def ReferenceEnergy : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    ‖V t‖^2+2*nu*(∫ r in Icc 0 t,dissip M v.grad r) = ‖a‖^2

/-- From cross-testing and the two genuine energy relations, derive
the physical relative energy inequality with the actual gradients. -/
theorem relative_energy (strong : ReferenceEnergy M v)
    (cross : CrossIdentity M h v) {t : ℝ} (ht : 0 ≤ t) :
    ‖U t-V t‖^2 + 2*nu*(∫ r in Icc 0 t, gradientGap M h.grad v.grad r) ≤
      2*(∫ r in Icc 0 t,relativeWork M h v r) := by
  rw [norm_sub_sq_real,gap_integral M h v ht]
  linarith only [h.energy t ht,strong t ht,cross t ht]

/-- Physical Serrin estimate. The spatial density must actually be
integrable; an undefined spatial integral cannot serve as evidence.
F is to be calibrated to the fourth power of the native midpoint
Sobolev norm of the same reference. -/
def SpatialEstimate (C : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ici 0),
    Integrable (relativeDensity M h v r) M.μ ∧
    |relativeWork M h v r|^4 ≤ C^4*F r*‖U r-V r‖^2*
      (gradientGap M h.grad v.grad r)^3

/-- This receiving theorem uses neither the relative energy inequality
nor equality of the two weak paths as a hypothesis. Remaining analytic
inputs: reference energy, compact cross-testing, and the spatial
Sobolev/Hölder estimate at the native midpoint order. -/
theorem same_path_of_cross_and_midpoint (hnu : 0 < nu)
    (C : ℝ) (F : ℝ → ℝ)
    (Fpos : ∀ t, 0 ≤ t → 0 ≤ F t)
    (Fint : ∀ T, 0 ≤ T → IntegrableOn F (Icc 0 T))
    (strong : ReferenceEnergy M v)
    (cross : CrossIdentity M h v)
    (space : SpatialEstimate M h v C F) :
    ∀ t, 0 ≤ t → U t = V t := by
  have spatial (T : ℝ) (_ : 0 ≤ T) :
      ∀ᵐ r ∂volume.restrict (Icc 0 T),
        0 ≤ F r ∧ 0 ≤ ‖U r-V r‖^2 ∧
        0 ≤ gradientGap M h.grad v.grad r ∧
        |relativeWork M h v r|^4 ≤ C^4*F r*‖U r-V r‖^2*
          (gradientGap M h.grad v.grad r)^3 := by
    have sub : volume.restrict (Icc 0 T) ≤ volume.restrict (Ici 0) :=
      Measure.restrict_mono Icc_subset_Ici_self le_rfl
    filter_upwards [ae_mono sub space,ae_restrict_mem (μ:=volume)
      (measurableSet_Icc (a:=0) (b:=T))] with r hr ht
    exact ⟨Fpos r ht.1,sq_nonneg _,gradientGap_nonneg M _ _ r,hr.2⟩
  have FE (T : ℝ) (hT : 0 ≤ T) :
      IntegrableOn (fun r => O3SerrinAbsorption.coefficient C nu*F r*‖U r-V r‖^2)
        (Icc 0 T) := by
    apply O3SerrinAbsorption.integrable_error_work (B:=4*‖a‖^2) hnu (by positivity)
      F (fun r => ‖U r-V r‖^2) (Fint T hT)
      ((error_measurable M h v).mono_measure
        (Measure.restrict_mono Icc_subset_Ici_self le_rfl))
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=T))]
        with r hr using ⟨Fpos r hr.1,sq_nonneg _⟩
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=T))]
        with r hr using error_bound M h v hnu hr.1
  have hz := O3SerrinAbsorption.zero_of_serrin hnu F
    (fun r => ‖U r-V r‖^2) (gradientGap M h.grad v.grad) (relativeWork M h v)
    Fpos (fun _ _ => sq_nonneg _) Fint
    (fun _ hT => gap_integrable M h v hT) FE
    (fun T _ => (work_measurable M h v).mono_measure
      (Measure.restrict_mono Icc_subset_Ici_self le_rfl))
    spatial (fun _ ht => relative_energy M h v strong cross ht)
  intro t ht
  have e := hz t ht
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith only [e,norm_nonneg (U t-V t)]

end Time
#check @relative_energy
#check @same_path_of_cross_and_midpoint
end
end AttackOnStokes.Bridges.O3CrossEnergy
