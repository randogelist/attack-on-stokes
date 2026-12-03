import MeasuremanSmoothFields
import Mathlib.Topology.ContinuousMap.Compact
import ModifiedNSE.PhysicalFourierDerivatives
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

open Set MeasureTheory ModifiedNSE
open scoped ContDiff

namespace Measureman

abbrev PeriodicDataCode (d : ℕ) :=
  C(Periodic.Torus d,Periodic.Space d) × SmoothFieldCode (Periodic.Space d) (Periodic.Space d)

private noncomputable def torusMean (d : ℕ) :
    C(Periodic.Torus d,Periodic.Space d) →L[ℝ] Periodic.Space d :=
  L1.integralCLM.comp (ContinuousMap.toLp 1 volume ℝ)

private theorem torusMean_apply {d : ℕ} (f : C(Periodic.Torus d,Periodic.Space d)) :
    torusMean d f = ∫ x, f x := by
  let F := ContinuousMap.toLp 1 volume ℝ f
  change L1.integralCLM F = _
  rw [← L1.integral_eq,L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) volume f)

private def periodicDataCodes (d : ℕ) : Set (PeriodicDataCode d) :=
  {z | z.2 ∈ smoothFieldCodes univ ∧
    (∀ x, z.2.1 x = z.1 (Periodic.quotientPoint x)) ∧ torusMean d z.1 = 0 ∧
    ∀ x, ∑ i : Fin d, (z.2.2 1 x (fun _ => EuclideanSpace.single i (1 : ℝ))) i = 0}

/-- Sup-norm convergence of the physical fields and compact-open convergence
of all derivatives of their periodic lifts define the smooth data topology. -/
noncomputable def periodicSmoothData (d : ℕ) : Submodule ℝ (PeriodicDataCode d) where
  carrier := periodicDataCodes d
  zero_mem' := by
    refine ⟨⟨?_,?_,?_⟩,fun _ => rfl,map_zero _,fun _ => by simp⟩
    · intro x _
      rfl
    · intro m _ x _
      exact hasFDerivWithinAt_const (𝕜 := ℝ) (0 : (Periodic.Space d) [×m]→L[ℝ] (Periodic.Space d)) x univ
    · intro n _
      exact continuousOn_const
  add_mem' := by
    intro x y hx hy
    obtain ⟨hx,hxe,hxm,hxd⟩ := hx
    obtain ⟨hy,hye,hym,hyd⟩ := hy
    refine ⟨hx.add hy,fun z => congrArg₂ (·+·) (hxe z) (hye z), ?_, fun z => ?_⟩
    · exact (map_add _ _ _).trans (by rw [hxm,hym,add_zero])
    · change ∑ i : Fin d, ((x.2.2 1 z (fun _ => EuclideanSpace.single i (1:ℝ))) i +
        (y.2.2 1 z (fun _ => EuclideanSpace.single i (1:ℝ))) i) = 0
      rw [Finset.sum_add_distrib,hxd,hyd,add_zero]
  smul_mem' := by
    intro r x hx
    obtain ⟨hx,hxe,hxm,hxd⟩ := hx
    refine ⟨⟨?_,?_,?_⟩,fun z => congrArg (r • ·) (hxe z), ?_, fun z => ?_⟩
    · intro z hz
      exact congrArg (r • ·) (hx.zero_eq z hz)
    · intro n hn z hz
      exact (hx.fderivWithin n hn z hz).const_smul r
    · intro n hn
      exact ((r • x).2.2 n).continuous.continuousOn
    · exact (map_smul (torusMean d) r _).trans (by rw [hxm,smul_zero])
    · change ∑ i : Fin d, r * (x.2.2 1 z (fun _ => EuclideanSpace.single i (1:ℝ))) i = 0
      rw [← Finset.mul_sum,hxd,mul_zero]

theorem isClosed_periodicSmoothData (d : ℕ) : IsClosed (periodicSmoothData d : Set (PeriodicDataCode d)) := by
  change IsClosed (periodicDataCodes d)
  unfold periodicDataCodes
  simp only [Set.ofPred_and,Set.ofPred_forall]
  refine ((isClosed_smoothFieldCodes convex_univ).preimage continuous_snd).inter
    ((isClosed_iInter fun x => isClosed_eq (by fun_prop) (by fun_prop)).inter
      ((isClosed_eq ((torusMean d).continuous.comp continuous_fst) continuous_const).inter
        (isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const)))

instance (d : ℕ) : PolishSpace (periodicSmoothData d) := by
  have hJets : PolishSpace (SmoothFieldCode (Periodic.Space d) (Periodic.Space d)) := polish_smoothFieldCode (E := Periodic.Space d) (F := Periodic.Space d)
  have hFields : PolishSpace C(Periodic.Torus d,Periodic.Space d) := by
    letI : MetricSpace C(Periodic.Torus d,Periodic.Space d) := inferInstance
    haveI : CompleteSpace C(Periodic.Torus d,Periodic.Space d) := inferInstance
    infer_instance
  have prodPolish (X Y : Type) [TopologicalSpace X] (hX : PolishSpace X)
      [TopologicalSpace Y] (hY : PolishSpace Y) : PolishSpace (X × Y) := by infer_instance
  letI : PolishSpace (PeriodicDataCode d) :=
    prodPolish _ _ hFields hJets
  exact (isClosed_periodicSmoothData d).polishSpace

theorem periodic_quotientPoint_surjective (d : ℕ) : Function.Surjective (@Periodic.quotientPoint d) := by
  intro x
  choose r hr using (fun i => QuotientAddGroup.mk_surjective (x i))
  exact ⟨WithLp.toLp 2 r,funext hr⟩

private theorem divergence_code {d : ℕ} (z : PeriodicDataCode d) (hJ : z.2 ∈ smoothFieldCodes univ)
    (he : ∀ x, z.2.1 x = z.1 (Periodic.quotientPoint x)) (x : Periodic.Space d) :
    Periodic.divergence z.1 (Periodic.quotientPoint x) =
      ∑ i : Fin d, (z.2.2 1 x (fun _ => EuclideanSpace.single i (1:ℝ))) i := by
  apply Finset.sum_congr rfl
  intro j _
  let v := EuclideanSpace.single j (1 : ℝ)
  have hl : HasDerivAt (fun r : ℝ => x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hquot (r : ℝ) : Periodic.quotientPoint (x+r • v) =
      Function.update (Periodic.quotientPoint x) j (Periodic.quotientPoint x j + (r : UnitAddCircle)) := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [v,Periodic.quotientPoint,PiLp.add_apply,PiLp.smul_apply,PiLp.single_apply,AddCircle.coe_add]
    · simp [v,Periodic.quotientPoint,PiLp.add_apply,PiLp.smul_apply,PiLp.single_apply,hi,Ne.symm hi,Function.update_of_ne hi]
  have hdiff := (contDiffOn_univ.mp hJ.contDiffOn).differentiable (by simp) x
  have hpath := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hc := (EuclideanSpace.proj j : Periodic.Space d →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0 hpath
  have hjet := hJ.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := 1)
    (WithTop.coe_le_coe.mpr le_top) uniqueDiffOn_univ (Set.mem_univ x)
  unfold Periodic.coordinateDerivative
  simp_rw [← hquot,← he]
  change deriv (fun r : ℝ => z.2.1 (x+r • v) j) 0 = _
  rw [show deriv (fun r : ℝ => z.2.1 (x+r • v) j) 0 = (fderiv ℝ z.2.1 x v) j from hc.deriv]
  rw [hjet,iteratedFDerivWithin_univ,iteratedFDeriv_one_apply]

theorem admissible_of_periodicSmoothData {d : ℕ} (z : periodicSmoothData d) :
    Periodic.Admissible z.val.1 := by
  obtain ⟨hj,he,hm,hd⟩ := z.property
  refine ⟨?_,?_,(torusMean_apply _).symm.trans hm⟩
  · rw [show (fun x => z.val.1 (Periodic.quotientPoint x)) = z.val.2.1 from (funext he).symm]
    exact contDiffOn_univ.mp hj.contDiffOn
  · intro y
    obtain ⟨x,rfl⟩ := periodic_quotientPoint_surjective d y
    exact (divergence_code z.val hj he x).trans (hd x)

/-- Every ordinary smooth, solenoidal, mean-zero periodic datum has a unique
code in the smooth data topology. -/
theorem existsUnique_periodicSmoothData {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a) :
    ∃! z : periodicSmoothData d, ⇑z.val.1 = a := by
  let A : C(Periodic.Torus d,Periodic.Space d) := ⟨a,InitialEnergy.continuous_of_admissible ha⟩
  let f (x : Periodic.Space d) := a (Periodic.quotientPoint x)
  obtain ⟨J,hJ,hv⟩ := exists_smoothFieldCode (D := univ) uniqueDiffOn_univ (ContinuousMap.id _)
    (fun _ => trivial) (fun _ _ => rfl) (f := f) ha.1.contDiffOn
  have hval (x) : J.1 x = A (Periodic.quotientPoint x) := hv (Set.mem_univ x)
  let z : PeriodicDataCode d := (A,J)
  have Hz : z ∈ periodicSmoothData d := ⟨hJ,hval,(torusMean_apply _).trans ha.2.2,fun x =>
    (divergence_code z hJ hval x).symm.trans (ha.2.1 _)⟩
  refine ⟨⟨z,Hz⟩,rfl,?_⟩
  intro y hy
  apply Subtype.ext
  obtain ⟨hY,heY,_,_⟩ := y.property
  have hphys : y.val.1 = A := ContinuousMap.ext fun x => congrFun hy x
  have he : y.val.2.1 = J.1 := ContinuousMap.ext fun x => (heY x).trans
    ((DFunLike.congr_fun hphys _).trans (hval x).symm)
  refine Prod.ext hphys (Prod.ext he ?_)
  funext n
  apply ContinuousMap.ext
  intro x
  have H (X : SmoothFieldCode (Periodic.Space d) (Periodic.Space d)) (h : X ∈ smoothFieldCodes univ) :=
    h.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (WithTop.coe_le_coe.mpr le_top)
      uniqueDiffOn_univ (Set.mem_univ x)
  exact (H _ hY).trans (he ▸ (H _ hJ).symm)

end Measureman

#print axioms Measureman.isClosed_periodicSmoothData
#print axioms Measureman.existsUnique_periodicSmoothData
