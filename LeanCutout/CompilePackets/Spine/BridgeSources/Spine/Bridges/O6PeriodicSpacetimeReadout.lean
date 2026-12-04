import Spine.Bridges.O6PeriodicWeakSpatial
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.Integral.Prod

/-!
# O6: joint spacetime representatives and two-time energy identity

A strongly measurable L²-valued curve has a jointly measurable
representative of every individual L² slice. The construction accelerates
the existing simple approximants, sums their telescoping differences,
and uses summability in L² to identify the pointwise series a.e. in
space at EACH time. For an a.e. strongly measurable curve, patch only
the exceptional time slices; product-a.e. strong measurability survives.

The physical energy curve and native high-order field are a.e. strongly
measurable on the half-line once the original graph reaches every
finite slab. The same graph supplies the two-time kinetic balance.
The full physical momentum equation is not proved in this file, nor
is the nonlinear fixed-law probability estimate. Source candidate only.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AttackOnStokes.Bridges.O6PeriodicSpacetimeReadout

open MeasureTheory Set Filter FourierTrace StokesSpectrum
open scoped ENNReal Topology Interval InnerProductSpace BigOperators
noncomputable section

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

section Representatives

variable {A Ω V : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
variable (μ : Measure Ω)

/-- Evaluation of a simple L²-valued curve has a jointly measurable
representative. Only finitely many spatial representatives occur. -/
theorem simple_uncurry_measurable (f : A →ₛ Lp V 2 μ) :
    Measurable (fun z : A × Ω => f z.1 z.2) := by
  intro s hs
  have eq : (fun z : A × Ω => f z.1 z.2) ⁻¹' s =
      ⋃ v : ↥f.range, (f ⁻¹' {v.val}) ×ˢ ((fun y => v.val y) ⁻¹' s) := by
    ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨⟨f z.1,f.mem_range_self z.1⟩,rfl,hz⟩
    · intro hz
      obtain ⟨v,hv,hy⟩ := mem_iUnion.mp hz
      have h : f z.1=v.val := hv
      change f z.1 z.2 ∈ s
      rw [h]
      exact hy
  rw [eq]
  exact MeasurableSet.iUnion (fun v =>
    (f.measurableSet_fiber v.val).prod (v.val.stronglyMeasurable.measurable hs))

/-- Jointly measurable representative at every time of a strongly
measurable L²-valued map. This does not claim that arbitrary choices
of Lp.coeFn representatives are jointly measurable. -/
theorem joint_rep_of_strong (f : A → Lp V 2 μ) (hf : StronglyMeasurable f) :
    ∃ raw : A → Ω → V, Measurable (Function.uncurry raw) ∧
      ∀ t, (fun y => f t y) =ᵐ[μ] raw t := by
  classical
  let eps (m : ℕ) : ℝ := (1/2)^m
  have eps_pos (m : ℕ) : 0 < eps m := by dsimp [eps]; positivity
  have exists_approx (m : ℕ) (t : A) :
      ∃ n : ℕ, ‖hf.approx n t-f t‖ < eps m := by
    have H := ((hf.tendsto_approx t).sub tendsto_const_nhds).norm
    have H' : Tendsto (fun n => ‖hf.approx n t-f t‖) atTop (𝓝 0) := by
      simpa only [sub_self,norm_zero] using H
    exact (H'.eventually_lt_const (eps_pos m)).exists
  let idx (m : ℕ) (t : A) := Nat.find (exists_approx m t)
  have midx (m : ℕ) : Measurable (idx m) := by
    apply measurable_find (exists_approx m)
    intro n
    exact measurableSet_lt
      (((hf.approx n).stronglyMeasurable.sub hf).norm.measurable)
      measurable_const
  let a (m : ℕ) (t : A) : Lp V 2 μ := hf.approx (idx m t) t
  have close (m : ℕ) (t : A) : ‖a m t-f t‖ ≤ eps m :=
    (Nat.find_spec (exists_approx m t)).le
  have ma (m : ℕ) : Measurable (fun z : A × Ω => a m z.1 z.2) := by
    let F (z : (A × Ω) × ℕ) := hf.approx z.2 z.1.1 z.1.2
    have mF : Measurable F := measurable_from_prod_countable_left
      (fun n => simple_uncurry_measurable μ (hf.approx n))
    exact mF.comp (measurable_id.prodMk ((midx m).comp measurable_fst))
  let delta (n : ℕ) (t : A) : Lp V 2 μ := a (n+1) t-a n t
  let e (n : ℕ) (z : A × Ω) : V := a (n+1) z.1 z.2-a n z.1 z.2
  have me (n : ℕ) : Measurable (e n) := (ma (n+1)).sub (ma n)
  have bound (n : ℕ) (t : A) : ‖delta n t‖ ≤ 2*eps n := by
    have eq : delta n t=(a (n+1) t-f t)-(a n t-f t) := by
      dsimp [delta]
      abel
    rw [eq]
    calc
      _ ≤ ‖a (n+1) t-f t‖+‖a n t-f t‖ := norm_sub_le _ _
      _ ≤ eps (n+1)+eps n := add_le_add (close _ _) (close _ _)
      _ ≤ _ := by
        dsimp only [eps]
        rw [pow_succ]
        linarith [pow_nonneg (show (0:ℝ)≤1/2 by norm_num) n]
  have sumNorm (t : A) : Summable (fun n => ‖delta n t‖) := by
    have h : Summable (fun n => 2*eps n) :=
      (summable_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)).mul_left 2
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => bound n t) h
  have converges (t : A) : Tendsto (fun n => a n t) atTop (𝓝 (f t)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simp only [dist_eq_norm]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num))
      (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun n => close n t)
  have partial (t : A) (n : ℕ) :
      (∑ j ∈ Finset.range n, delta j t)=a n t-a 0 t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      dsimp only [delta]
      abel
  have tel (t : A) : HasSum (fun n => delta n t) (f t-a 0 t) := by
    apply (hasSum_iff_tendsto_nat_of_summable_norm (sumNorm t)).mpr
    simpa only [partial] using (converges t).sub tendsto_const_nhds
  let good : Set (A × Ω) := {z | (∑' n, ‖e n z‖ₑ) < ⊤}
  have good_meas : MeasurableSet good :=
    measurableSet_lt
      (Measurable.tsum (fun n => continuous_enorm.measurable.comp (me n)))
      measurable_const
  let series (z : A × Ω) : V := if z∈good then ∑' n,e n z else 0
  let trunc (n : ℕ) (z : A × Ω) : V :=
    if z∈good then ∑ j ∈ Finset.range n,e j z else 0
  have mtrunc (n : ℕ) : Measurable (trunc n) := by
    apply Measurable.ite good_meas _ measurable_const
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (me n)
  have lim : Tendsto trunc atTop (𝓝 series) := by
    apply tendsto_pi_nhds.mpr
    intro z
    by_cases hz : z∈good
    · have h : Summable (fun n => ‖e n z‖) :=
        tsum_enorm_ne_top_iff_summable_norm.mp (ne_of_lt hz)
      simpa only [trunc,series,if_pos hz] using h.of_norm.hasSum.tendsto_sum_nat
    · simp only [trunc,series,if_neg hz,tendsto_const_nhds]
  have mseries : Measurable series :=
    (stronglyMeasurable_of_tendsto atTop
      (fun n => (mtrunc n).stronglyMeasurable) lim).measurable
  let raw (t : A) (y : Ω) := a 0 t y+series (t,y)
  refine ⟨raw,(ma 0).add mseries,?_⟩
  intro t
  have htop : (∑' n, ‖delta n t‖ₑ) ≠ ⊤ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr (sumNorm t)
  have hread := Lp.coeFn_tsum (f:=fun n => delta n t) htop
  rw [(tel t).tsum_eq] at hread
  have habs : ∀ᵐ y ∂μ, Summable (fun n => ‖delta n t y‖) := by
    apply summable_norm_of_tsum_eLpNorm_ne_top (p:=(2:ℝ≥0∞)) (by norm_num)
      (fun n => (delta n t).aestronglyMeasurable)
    simpa only [Lp.enorm_def] using htop
  have hdelta : ∀ᵐ y ∂μ, ∀ n : ℕ, delta n t y=e n (t,y) :=
    ae_all_iff.mpr (fun n => Lp.coeFn_sub (a (n+1) t) (a n t))
  filter_upwards [hread,habs,hdelta,Lp.coeFn_sub (f t) (a 0 t)] with y hsum hn hd hsub
  have hnorm : Summable (fun n => ‖e n (t,y)‖) :=
    hn.congr (fun n => congrArg norm (hd n))
  have hg : (t,y)∈good :=
    lt_top_iff_ne_top.mpr (tsum_enorm_ne_top_iff_summable_norm.mpr hnorm)
  have eq : (∑' n,e n (t,y))=f t y-a 0 t y := by
    calc
      _ = ∑' n,delta n t y := tsum_congr (fun n => (hd n).symm)
      _ = (f t-a 0 t) y := hsum.symm
      _ = _ := hsub
  simp only [raw,series,if_pos hg,eq]
  abel

/-- Patch exceptional time slices without changing joint product-a.e.
measurability. The equality of the L² class holds for EVERY time,
including the exceptional times of the time measurability hypothesis. -/
theorem joint_rep_of_ae (τ : Measure A) (f : A → Lp V 2 μ)
    (hf : AEStronglyMeasurable f τ) :
    ∃ raw : A → Ω → V,
      AEStronglyMeasurable (Function.uncurry raw) (τ.prod μ) ∧
      ∀ t, (fun y => f t y) =ᵐ[μ] raw t := by
  classical
  obtain ⟨g,mg,hg⟩ := joint_rep_of_strong μ (hf.mk f) hf.stronglyMeasurable_mk
  let raw (t : A) (y : Ω) :=
    if f t=hf.mk f t then g t y else f t y
  have same : Function.uncurry raw =ᵐ[τ.prod μ] Function.uncurry g := by
    filter_upwards [(quasiMeasurePreserving_fst (μ:=τ) (ν:=μ)).ae hf.ae_eq_mk] with z hz
    simp [Function.uncurry,raw,hz]
  refine ⟨raw,mg.stronglyMeasurable.aestronglyMeasurable.congr same.symm,?_⟩
  intro t
  by_cases ht : f t=hf.mk f t
  · simpa only [raw,if_pos ht,ht] using hg t
  · exact ae_of_all _ (fun y => by simp [raw,ht])

end Representatives

section Time

open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O6PeriodicEnergyReadout O6PeriodicActionClosure O6PeriodicDissipation
variable (q : ℕ)
local notation "G" => FourierTrace.periodic (q+2) true
local notation "M" => D3_QFB.EnergyPath.periodic (q+2)
local notation "E" => D3_QFB.EnergyPath.Field M
local notation "B" => CriticalDuhamel.Periodic.convection q true
local notation "s" => ((q:ℝ)/2)

theorem halfline_cover :
    (⋃ n : ℕ, Icc (0:ℝ) (horizon n))=Ici 0 := by
  ext t
  constructor
  · intro ht
    obtain ⟨n,hn⟩ := mem_iUnion.mp ht
    exact hn.1
  · intro ht
    obtain ⟨n,hn⟩ := exists_nat_gt t
    refine mem_iUnion.mpr ⟨n,ht,?_⟩
    unfold horizon
    linarith

variable {ν : ℝ} (hν : 0 < ν) (x : H G)

/-- A single high-coordinate field, determined by the canonical trace
and the injective Stokes embedding. Its identification on every slab
is only a.e. in time, as required by the actual graph. -/
def highField (t : ℝ) : H G :=
  Function.invFun (J G) (CriticalLifetime.velocity G false B hν x t)

theorem highField_on_slab {T : ℝ} (hT : 0<T)
    (z : CriticalEndpoint.Slab G T) (hi : z.val.1=x)
    (sol : CriticalEndpoint.solves G false (-B) hT hν z) :
    highField q hν x =ᵐ[volume.restrict (Icc 0 T)] (z.val.2.1 : ℝ → H G) := by
  have tr := CriticalLifetime.velocity_eq G false B hν x
    (periodic_embeddings q true hν) hT z hi sol
  filter_upwards [StokesEvaluation.trace_ae (FourierTrace.scale G) hT z,
    ae_restrict_mem measurableSet_Icc] with t he ht
  have hv : CriticalLifetime.velocity G false B hν x t=J G (z.val.2.1 t) :=
    (tr ht).symm.trans he
  unfold highField
  rw [hv,Function.leftInverse_invFun (StokesCausality.injective_embedding G)]

theorem highField_measurable
    (reach : ∀ T, 0<T → CriticalLifetime.Reaches G false B hν x T) :
    AEStronglyMeasurable (highField q hν x) (volume.restrict (Ici 0)) := by
  rw [← halfline_cover,aestronglyMeasurable_iUnion_iff]
  intro n
  have hn : 0<horizon n := by unfold horizon; positivity
  obtain ⟨hT,z,hi,sol⟩ := reach (horizon n) hn
  exact (Lp.aestronglyMeasurable z.val.2.1).congr
    (highField_on_slab q hν x hT z hi sol).symm

theorem physicalTrace_measurable
    (reach : ∀ T, 0<T → CriticalLifetime.Reaches G false B hν x T) :
    AEStronglyMeasurable (physicalTrace q hν x) (volume.restrict (Ici 0)) := by
  rw [← halfline_cover,aestronglyMeasurable_iUnion_iff]
  intro n
  have hn : 0<horizon n := by unfold horizon; positivity
  exact (physicalTrace_continuousOn_reached q hν x
    (reach (horizon n) hn)).aestronglyMeasurable measurableSet_Icc

/-- This is the velocity representative required by Witness.represents
and Witness.measurableRaw. There is no exceptional-time restriction
in the spatial L² identification. -/
theorem physicalTrace_joint_rep
    (reach : ∀ T, 0<T → CriticalLifetime.Reaches G false B hν x T) :
    ∃ raw : ℝ → UnitAddTorus (Fin (q+2)) → Vec (q+2),
      AEStronglyMeasurable (Function.uncurry raw)
        ((volume.restrict (Ici 0)).prod M.μ) ∧
      ∀ t, (fun y => physicalTrace q hν x t y) =ᵐ[M.μ] raw t :=
  joint_rep_of_ae M.μ (volume.restrict (Ici 0)) _
    (physicalTrace_measurable q hν x reach)

theorem physicalTrace_matches_high_ae
    (reach : ∀ T, 0<T → CriticalLifetime.Reaches G false B hν x T) :
    ∀ᵐ t ∂volume.restrict (Ici 0),
      Matches q s (J G (highField q hν x t)) (physicalTrace q hν x t) := by
  rw [← halfline_cover,ae_restrict_iUnion_iff]
  intro n
  have hn : 0<horizon n := by unfold horizon; positivity
  obtain ⟨hT,z,hi,sol⟩ := reach (horizon n) hn
  filter_upwards [highField_on_slab q hν x hT z hi sol,
    StokesEvaluation.trace_ae (FourierTrace.scale G) hT z,
    ae_restrict_mem measurableSet_Icc] with t hhigh htrace ht
  rw [hhigh,physicalTrace_on_slab q hν x hT z hi sol ht,htrace]
  exact decodeL2_matches q s (by positivity) _

/-- Exact two-time kinetic balance with the actual physical Fourier
dissipation. Finiteness of that extended charge on every compact slab
was proved before its conversion to a real integral. -/
theorem physical_energy_between
    (a : E) (ha : Matches q s x a)
    (reach : ∀ T, 0<T → CriticalLifetime.Reaches G false B hν x T)
    {r t : ℝ} (hr : 0 ≤ r) (hrt : r ≤ t) :
    ‖physicalTrace q hν x t‖^2 +
      2*ν*(∫ z in Icc r t, (torusSq (q+2) 2 (physicalTrace q hν x z)).toReal) =
      ‖physicalTrace q hν x r‖^2 := by
  let D := fun z => (torusSq (q+2) 2 (physicalTrace q hν x z)).toReal
  have hT : 0<t+1 := by linarith
  obtain ⟨_,hi,bal⟩ := reached_kinetic_balance q hν x a ha (reach (t+1) hT)
  have hrT : r∈Icc (0:ℝ) (t+1) := ⟨hr,by linarith⟩
  have htT : t∈Icc (0:ℝ) (t+1) := ⟨hr.trans hrt,by linarith⟩
  have h0r : IntervalIntegrable D volume 0 r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr
      (hi.mono_set (Icc_subset_Icc_right hrT.2))
  have hrt' : IntervalIntegrable D volume r t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hrt).mpr
      (hi.mono_set (Icc_subset_Icc hr htT.2))
  have eq := intervalIntegral.integral_add_adjacent_intervals h0r hrt'
  rw [intervalIntegral.integral_of_le hr,intervalIntegral.integral_of_le hrt,
    intervalIntegral.integral_of_le (hr.trans hrt),
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc] at eq
  have er := bal r hrT
  have et := bal t htT
  change ‖physicalTrace q hν x r‖^2+2*ν*(∫ z in Icc 0 r,D z)=‖a‖^2 at er
  change ‖physicalTrace q hν x t‖^2+2*ν*(∫ z in Icc 0 t,D z)=‖a‖^2 at et
  change ‖physicalTrace q hν x t‖^2+2*ν*(∫ z in Icc r t,D z)=_
  linarith only [er,et,congrArg (fun z : ℝ => 2*ν*z) eq]

end Time

#check @joint_rep_of_strong
#check @joint_rep_of_ae
#check @highField_measurable
#check @physicalTrace_joint_rep
#check @physicalTrace_matches_high_ae
#check @physical_energy_between

end
end AttackOnStokes.Bridges.O6PeriodicSpacetimeReadout
