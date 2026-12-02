import MeasuremanSmoothFields
import MeasuremanAnalyticEvents
import MeasuremanEuclideanProbability

open Filter Set Topology MeasureTheory
open scoped Topology Laplacian FourierTransform SchwartzMap ENNReal

namespace Measureman

private abbrev HalfSpace (V : Type*) := (Ici (0:ℝ)) ×ˢ (univ : Set V)

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem spatial_jet {f : ℝ × V → F} {J : ℝ × V → FormalMultilinearSeries ℝ (ℝ × V) F}
    (h : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) f J (HalfSpace V)) {t : ℝ} (ht : 0 ≤ t)
    (x : V) (n : ℕ) (u : Fin n → V) :
    iteratedFDeriv ℝ n (fun y => f (t,y)) x u = J (t,x) n (fun i => (0,u i)) := by
  let g : V →ᴬ[ℝ] (ℝ × V) := (ContinuousAffineMap.const ℝ V t).prod (ContinuousAffineMap.id ℝ V)
  have he : g ⁻¹' HalfSpace V = univ := eq_univ_of_forall (fun _ => ⟨ht, trivial⟩)
  have hh := h.comp_continuousAffineMap g
  rw [he] at hh
  have H := hh.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (WithTop.coe_le_coe.mpr le_top)
    uniqueDiffOn_univ (mem_univ x)
  rw [iteratedFDerivWithin_univ] at H
  exact (congrArg (fun (A : V [×n]→L[ℝ] F) => A u) H).symm

private theorem spatial_first {f : ℝ × V → F} {J : ℝ × V → FormalMultilinearSeries ℝ (ℝ × V) F}
    (h : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) f J (HalfSpace V)) {t : ℝ} (ht : 0 ≤ t) (x v : V) :
    fderiv ℝ (fun y => f (t,y)) x v = J (t,x) 1 (fun _ => (0,v)) := by
  simpa only [iteratedFDeriv_one_apply] using spatial_jet h ht x 1 (fun _ => v)

private theorem temporal_first_within {f : ℝ × V → F} {J : ℝ × V → FormalMultilinearSeries ℝ (ℝ × V) F}
    (h : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) f J (HalfSpace V)) {t : ℝ} (ht : 0 ≤ t) (x : V) :
    derivWithin (fun s => f (s,x)) (Ici 0) t = J (t,x) 1 (fun _ => (1,0)) := by
  let g : ℝ →ᴬ[ℝ] (ℝ × V) := (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ x)
  have he : g ⁻¹' HalfSpace V = Ici 0 := by ext; simp [HalfSpace,g]
  have hh := h.comp_continuousAffineMap g
  rw [he] at hh
  have H := hh.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := 1) (WithTop.coe_le_coe.mpr le_top)
    (uniqueDiffOn_Ici (0:ℝ)) ht
  have hv := congrArg (fun (A : ℝ [×1]→L[ℝ] F) => A (fun _ => 1)) H
  rw [iteratedFDerivWithin_one_apply ((uniqueDiffOn_Ici (0:ℝ)) t ht)] at hv
  exact hv.symm

private theorem temporal_first {f : ℝ × V → F} {J : ℝ × V → FormalMultilinearSeries ℝ (ℝ × V) F}
    (h : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) f J (HalfSpace V)) {t : ℝ} (ht : 0 < t) (x : V) :
    deriv (fun s => f (s,x)) t = J (t,x) 1 (fun _ => (1,0)) := by
  let g : ℝ →ᴬ[ℝ] (ℝ × V) := (ContinuousAffineMap.id ℝ ℝ).prod (ContinuousAffineMap.const ℝ ℝ x)
  have he : g ⁻¹' HalfSpace V = Ici 0 := by ext; simp [HalfSpace,g]
  have hh := h.comp_continuousAffineMap g
  rw [he] at hh
  have H := hh.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := 1) (WithTop.coe_le_coe.mpr le_top)
    (uniqueDiffOn_Ici (0:ℝ)) ht.le
  have hdiff : ContDiffAt ℝ 1 (f ∘ g) t :=
    (hh.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top) t ht.le).contDiffAt (Ici_mem_nhds ht)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Ici _) hdiff ht.le] at H
  have hv := congrArg (fun (A : ℝ [×1]→L[ℝ] F) => A (fun _ => 1)) H
  rw [iteratedFDeriv_one_apply] at hv
  exact hv.symm

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev FlowPair (d : ℕ) :=
  SmoothFieldCode (ℝ × Space d) (Space d) × SmoothFieldCode (ℝ × Space d) ℝ

private def flowWitnesses (d : ℕ) (ν : ℝ) : Set (FlowPair d) :=
  {w | let e := EuclideanSpace.basisFun (Fin d) ℝ
       let U := w.1.1
       let J := w.1.2
       let Q := w.2.2
       w.1 ∈ smoothFieldCodes (HalfSpace (Space d)) ∧ w.2 ∈ smoothFieldCodes (HalfSpace (Space d)) ∧
       (∀ t ≥ 0, ∀ x, ∑ i, (J 1 (t,x) (fun _ => (0,e i))) i = 0) ∧
       ∀ t > 0, ∀ x i,
         (J 1 (t,x) (fun _ => (1,0)) + J 1 (t,x) (fun _ => (0,U (t,x)))) i =
           (ν • ∑ j, J 2 (t,x) (fun _ => (0,e j))) i - Q 1 (t,x) (fun _ => (0,e i))}

private theorem closed_flowWitnesses (d : ℕ) (ν : ℝ) : IsClosed (flowWitnesses d ν) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hc : Convex ℝ (HalfSpace (Space d)) := (convex_Ici (0:ℝ)).prod convex_univ
  unfold flowWitnesses
  dsimp only
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine ((isClosed_smoothFieldCodes hc).preimage continuous_fst).inter
    (((isClosed_smoothFieldCodes hc).preimage continuous_snd).inter (IsClosed.inter ?_ ?_))
  · exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun x =>
      isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_iInter fun x => isClosed_iInter fun i =>
      isClosed_eq (by fun_prop) (by fun_prop)

private theorem coded_laplacian {d : ℕ} {f : ℝ × Space d → F}
    {J : ℝ × Space d → FormalMultilinearSeries ℝ (ℝ × Space d) F}
    (h : HasFTaylorSeriesUpToOn (⊤ : ℕ∞) f J (HalfSpace (Space d)))
    {t : ℝ} (ht : 0 ≤ t) (x : Space d) :
    (Δ (fun y => f (t,y))) x =
      ∑ i, J (t,x) 2 (fun _ => (0,EuclideanSpace.basisFun (Fin d) ℝ i)) := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin d) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [spatial_jet h ht]
  congr 1
  funext u
  fin_cases u <;> rfl

private theorem fieldEquations_iff {d : ℕ} (ν : ℝ) (w : FlowPair d)
    {u : ℝ → Space d → Space d} {P : ℝ → Space d → ℝ}
    (hu : w.1 ∈ smoothFieldCodes (HalfSpace (Space d))) (hP : w.2 ∈ smoothFieldCodes (HalfSpace (Space d)))
    (eu : EqOn w.1.1 (fun z => u z.1 z.2) (HalfSpace (Space d)))
    (ep : EqOn w.2.1 (fun z => P z.1 z.2) (HalfSpace (Space d))) :
    w ∈ flowWitnesses d ν ↔
      let e := EuclideanSpace.basisFun (Fin d) ℝ
      (∀ t ≥ 0, ∀ x, ∑ i, (fderiv ℝ (u t) x (e i)) i = 0) ∧
        ∀ t > 0, ∀ x i, (deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x)) i =
          (ν • (Δ (u t)) x) i - fderiv ℝ (P t) x (e i) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have U := hu.congr eu.symm
  have Q := hP.congr ep.symm
  have hd (t) (ht : 0 ≤ t) (x) : ∀ i,
      (fderiv ℝ (u t) x (e i)) i = (w.1.2 1 (t,x) (fun _ => (0,e i))) i :=
    fun i => congrArg (fun z : Space d => z i) (spatial_first U ht x (e i))
  have hm (t) (ht : 0 < t) (x) (i : Fin d) :
      ((deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x)) i =
       (ν • (Δ (u t)) x) i - fderiv ℝ (P t) x (e i)) ↔
      ((w.1.2 1 (t,x) (fun _ => (1,0)) + w.1.2 1 (t,x) (fun _ => (0,w.1.1 (t,x)))) i =
       (ν • ∑ j, w.1.2 2 (t,x) (fun _ => (0,e j))) i - w.2.2 1 (t,x) (fun _ => (0,e i))) := by
    have hex := eu (show (t,x) ∈ HalfSpace (Space d) from ⟨ht.le,trivial⟩)
    rw [temporal_first U ht x, spatial_first U ht.le x (u t x), spatial_first Q ht.le x (e i), coded_laplacian U ht.le x]
    change w.1.1 (t,x) = u t x at hex
    rw [hex]
  constructor
  · rintro ⟨_,_,hdiv,hpde⟩
    refine ⟨fun t ht x => ?_, fun t ht x i => (hm t ht x i).mpr (hpde t ht x i)⟩
    simpa only [e, hd t ht x] using hdiv t ht x
  · rintro ⟨hdiv,hpde⟩
    refine ⟨hu,hP,fun t ht x => ?_, fun t ht x i => (hm t ht x i).mp (hpde t ht x i)⟩
    simpa only [e, hd t ht x] using hdiv t ht x


/-- The positive-time momentum identity of a smooth half-space solution extends
to time zero using the right time derivative. -/
theorem smooth_momentum_on_closed_halfline {d : ℕ} (ν : ℝ)
    (u : ℝ → Space d → Space d) (P : ℝ → Space d → ℝ)
    (hu : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × Space d => u z.1 z.2) (HalfSpace (Space d)))
    (hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun z : ℝ × Space d => P z.1 z.2) (HalfSpace (Space d)))
    (hm : ∀ t > 0, ∀ x i, (deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x)) i =
        (ν • (Δ (u t)) x) i - fderiv ℝ (P t) x (EuclideanSpace.basisFun (Fin d) ℝ i)) :
    ∀ t ≥ 0, ∀ x i, (derivWithin (fun s => u s x) (Ici 0) t + fderiv ℝ (u t) x (u t x)) i =
        (ν • (Δ (u t)) x) i - fderiv ℝ (P t) x (EuclideanSpace.basisFun (Fin d) ℝ i) := by
  let V := Space d
  let D := HalfSpace V
  have hud : UniqueDiffOn ℝ D := (uniqueDiffOn_Ici (0:ℝ)).prod uniqueDiffOn_univ
  let r : C(ℝ × V,ℝ × V) := ⟨fun z => (max z.1 0,z.2), (continuous_fst.max continuous_const).prodMk continuous_snd⟩
  have hr (z : ℝ × V) : r z ∈ D := ⟨(show 0 ≤ max z.1 0 from le_max_right _ _),trivial⟩
  have hid (z : ℝ × V) (hz : z ∈ D) : r z = z := Prod.ext (max_eq_left hz.1) rfl
  obtain ⟨U,hU,eU⟩ := exists_smoothFieldCode hud r hr hid hu
  obtain ⟨Q,hQ,eQ⟩ := exists_smoothFieldCode hud r hr hid hp
  have h := hU.congr eU.symm
  have q := hQ.congr eQ.symm
  intro t ht x i
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let L (s : ℝ) := (U.2 1 (s,x) (fun _ => (1,0)) + U.2 1 (s,x) (fun _ => (0,U.1 (s,x)))) i
  let R (s : ℝ) := (ν • ∑ j, U.2 2 (s,x) (fun _ => (0,e j))) i - Q.2 1 (s,x) (fun _ => (0,e i))
  have hL : Continuous L := by dsimp [L]; fun_prop
  have hR : Continuous R := by dsimp [R]; fun_prop
  have hpos : Ioi (0 : ℝ) ⊆ {s | L s = R s} := by
    intro s hs
    change 0 < s at hs
    change L s = R s
    have H := hm s hs x i
    rw [temporal_first h hs x, spatial_first h hs.le x (u s x), coded_laplacian h hs.le x,
      spatial_first q hs.le x (e i)] at H
    have hval : U.1 (s,x) = u s x := eU (show (s,x) ∈ D from ⟨(show 0 ≤ s from hs.le),trivial⟩)
    simpa only [L,R,hval] using H
  have he := closure_minimal hpos (isClosed_eq hL hR)
  rw [closure_Ioi] at he
  have H := he ht
  change L t = R t at H
  rw [temporal_first_within h ht x, spatial_first h ht x (u t x), coded_laplacian h ht x,
    spatial_first q ht x (e i)]
  simpa only [L,R,eU (show (t,x) ∈ D from ⟨ht,trivial⟩)] using H

private noncomputable def flowTrace (d : ℕ) (w : FlowPair d) : C(Space d,Space d) :=
  w.1.1.comp ⟨fun x => (0,x), continuous_const.prodMk continuous_id⟩

private noncomputable def datumTrace {d : ℕ} (g : solenoidalSchwartz d) : C(Space d,Space d) := ⟨g.val, g.val.continuous⟩

private theorem regular_iff_trace {d : ℕ} (ν : ℝ) (g : solenoidalSchwartz d) :
    EuclideanGlobalRegular ν g ↔ datumTrace g ∈ flowTrace d '' flowWitnesses d ν := by
  let V := Space d
  let D := HalfSpace V
  have hud : UniqueDiffOn ℝ D := (uniqueDiffOn_Ici (0:ℝ)).prod uniqueDiffOn_univ
  let r : C(ℝ × V,ℝ × V) := ⟨fun z => (max z.1 0,z.2), (continuous_fst.max continuous_const).prodMk continuous_snd⟩
  have hr (z : ℝ × V) : r z ∈ D := ⟨(show 0 ≤ max z.1 0 from le_max_right _ _),trivial⟩
  have hid (z : ℝ × V) (hz : z ∈ D) : r z = z := Prod.ext (max_eq_left hz.1) rfl
  constructor
  · rintro ⟨u,P,hinit,hu,hp,hdiv,hm⟩
    obtain ⟨U,hU,eU⟩ := exists_smoothFieldCode hud r hr hid hu
    obtain ⟨Q,hQ,eQ⟩ := exists_smoothFieldCode hud r hr hid hp
    refine ⟨(U,Q), (fieldEquations_iff ν (U,Q) hU hQ eU eQ).mpr ⟨hdiv,hm⟩, ?_⟩
    apply ContinuousMap.ext
    intro x
    exact (eU (show (0,x) ∈ D from ⟨(show (0:ℝ) ≤ 0 from le_rfl),trivial⟩)).trans (congrFun hinit x)
  · rintro ⟨w,hw,htrace⟩
    let u (t : ℝ) (x : V) := w.1.1 (t,x)
    let P (t : ℝ) (x : V) := w.2.1 (t,x)
    have hU := hw.1
    have hQ := hw.2.1
    obtain ⟨hdiv,hm⟩ := (fieldEquations_iff ν w (u := u) (P := P) hU hQ (fun _ _ => rfl) (fun _ _ => rfl)).mp hw
    refine ⟨u,P,funext (fun x => DFunLike.congr_fun htrace x), hU.contDiffOn, hQ.contDiffOn,hdiv,hm⟩

private theorem polish_product {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [PolishSpace A] [PolishSpace B] : PolishSpace (A × B) := by infer_instance

/-- The entire existential regularity event is measurable in the completion
of every finite Borel law on real divergence-free Schwartz data. -/
theorem euclideanGlobalRegular_nullMeasurableSet {d : ℕ} (ν : ℝ) :
    letI := borel (solenoidalSchwartz d)
    ∀ (μ : Measure (solenoidalSchwartz d)) [IsFiniteMeasure μ],
      NullMeasurableSet {g | EuclideanGlobalRegular ν g} μ := by
  let _ := borel (solenoidalSchwartz d)
  let _ : BorelSpace (solenoidalSchwartz d) := ⟨rfl⟩
  intro μ hμ
  let V := Space d
  let _ : MeasurableSpace C(V,V) := borel _
  let _ : BorelSpace C(V,V) := ⟨rfl⟩
  have hc : Continuous (@datumTrace d) := by
    let B := SchwartzMap.toBoundedContinuousFunctionCLM ℝ V V
    have H : Continuous (fun f : BoundedContinuousFunction V V => f.toContinuousMap) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact continuous_eval
    exact H.comp (B.continuous.comp continuous_subtype_val)
  have ht : Continuous (flowTrace d) := (ContinuousMap.continuous_precomp _).comp
    (continuous_fst.comp continuous_fst)
  have : PolishSpace (SmoothFieldCode (ℝ × Space d) (Space d)) := polish_smoothFieldCode
  have : PolishSpace (SmoothFieldCode (ℝ × Space d) ℝ) := polish_smoothFieldCode
  have : PolishSpace (FlowPair d) := polish_product
    (A := SmoothFieldCode (ℝ × Space d) (Space d)) (B := SmoothFieldCode (ℝ × Space d) ℝ)
  have hpol : PolishSpace (flowWitnesses d ν) := (closed_flowWitnesses d ν).polishSpace
  have ha : AnalyticSet (flowTrace d '' flowWitnesses d ν) := by
    rw [image_eq_range]
    exact analyticSet_range_of_polishSpace (ht.comp continuous_subtype_val)
  have he : {g | EuclideanGlobalRegular ν g} = datumTrace ⁻¹' (flowTrace d '' flowWitnesses d ν) :=
    Set.ext (regular_iff_trace ν)
  rw [he]
  exact (analytic_nullMeasurableSet ha (μ.map datumTrace)).preimage ⟨hc.measurable, Measure.AbsolutelyContinuous.rfl⟩

theorem euclideanRegularLargeData_nullMeasurableSet {d : ℕ} (hd : 1 < d) (ν R : ℝ) :
    letI := borel (solenoidalSchwartz d)
    ∀ (μ : Measure (solenoidalSchwartz d)) [IsFiniteMeasure μ],
      NullMeasurableSet (euclideanRegularLargeData d ν R) μ := by
  let _ := borel (solenoidalSchwartz d)
  let _ : BorelSpace (solenoidalSchwartz d) := ⟨rfl⟩
  intro μ hμ
  let V := Space d
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (by omega)
  let I := SchwartzMap.postcompCLM (E := V) (complexifyVelocity d)
  have hdim : 1 < Module.finrank ℝ V := by simpa [V,Space] using hd
  have hc : Continuous (fun g : solenoidalSchwartz d => I g.val) := I.continuous.comp continuous_subtype_val
  apply (euclideanGlobalRegular_nullMeasurableSet ν μ).inter
  exact ((isOpen_lt continuous_const ((((SchwartzMap.toLpCLM ℝ V 2 volume).continuous.comp continuous_subtype_val).norm).pow 2)).inter
    (isOpen_lt continuous_const ((continuous_homogeneous_fourier_norm (d-2)).comp hc))).measurableSet.nullMeasurableSet

/-- Gaussian families for the Euclidean smooth PDE event on the real
divergence-free Schwartz space. Each law uses only finitely many strictly positive variance changes.
The full joint event is measurable for each completed law. -/
theorem euclidean_smooth_event_gaussian_family {d : ℕ} (hd : 1 < d) :
    letI := borel (solenoidalSchwartz d)
    ∃ S : (ℕ → ℝ) → solenoidalSchwartz d, Measurable S ∧ CenteredFullSupportGaussian (standardCoordinateLaw.map S) ∧
      ∀ ν > 0, ∃ (s : ℝ → Finset ℕ) (r : ℝ → ℕ → ℝ),
        (∀ R j, 0 < r R j) ∧ (∀ R j, j ∉ s R → r R j = 1) ∧
        let μ (R : ℝ) := standardCoordinateLaw.map (fun ω => S (fun j => r R j * ω j))
        (∀ R, CenteredFullSupportGaussian (μ R) ∧ μ R ≪ standardCoordinateLaw.map S ∧
          standardCoordinateLaw.map S ≪ μ R ∧ NullMeasurableSet (euclideanRegularLargeData d ν R) (μ R)) ∧
        Tendsto (fun R => μ R (euclideanRegularLargeData d ν R)) atTop (𝓝 1) := by
  let _ := borel (solenoidalSchwartz d)
  obtain ⟨S,hm,hγ,hν⟩ := exists_euclidean_gaussian_family hd
  refine ⟨S,hm,hγ,fun ν hv => ?_⟩
  obtain ⟨s,r,hpos,hone,hg,_,hlim⟩ := hν ν hv
  refine ⟨s,r,hpos,hone,fun R => ?_,hlim⟩
  obtain ⟨h,hac,hca⟩ := hg R
  let _ := h.gaussian.toIsProbabilityMeasure
  exact ⟨h,hac,hca,euclideanRegularLargeData_nullMeasurableSet hd ν R _⟩

end Measureman

#print axioms Measureman.smooth_momentum_on_closed_halfline
#print axioms Measureman.euclideanGlobalRegular_nullMeasurableSet
#print axioms Measureman.euclideanRegularLargeData_nullMeasurableSet
#print axioms Measureman.euclidean_smooth_event_gaussian_family
