import PriorityBase.PeriodicCylinder

/-! Upward periodic regularity for products of independent coordinate blocks.
The block velocities solve their original unforced equations at the same viscosity. -/
namespace PriorityBase.PeriodicAscent
open ModifiedNSE ModifiedNSE.Periodic Set MeasureTheory
open scoped ContDiff ENNReal
noncomputable section
variable {m n : ℕ}

private def project {d k : ℕ} (e : Fin k → Fin d) (x : Torus d) : Torus k := fun i => x (e i)

private def projectCLM {d k : ℕ} (e : Fin k → Fin d) : Space d →L[ℝ] Space k :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => PiLp.proj 2 (fun _ : Fin d => ℝ) (e i))

private def joinCLM : Space m × Space n →L[ℝ] Space (m+n) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (m+n) => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.append (fun i => (EuclideanSpace.proj i).comp
      (ContinuousLinearMap.fst ℝ (Space m) (Space n))) (fun j => (EuclideanSpace.proj j).comp
      (ContinuousLinearMap.snd ℝ (Space m) (Space n)))))

/-- The first block depends on its own coordinates and the second on the complementary coordinates. -/
def productField (a : Physical.Field m) (b : Physical.Field n) : Physical.Field (m+n) :=
  fun x => joinCLM (a (project (Fin.castAdd n) x), b (project (Fin.natAdd m) x))

private theorem component_left (a : Physical.Field m) (b : Physical.Field n) (x : Torus (m+n)) (i : Fin m) :
    productField a b x (Fin.castAdd n i) = a (project (Fin.castAdd n) x) i := by
  change (Fin.append (α := Space m × Space n →L[ℝ] ℝ) _ _ (Fin.castAdd n i)) _ = _
  rw [Fin.append_left]; rfl

private theorem component_right (a : Physical.Field m) (b : Physical.Field n) (x : Torus (m+n)) (i : Fin n) :
    productField a b x (Fin.natAdd m i) = b (project (Fin.natAdd m) x) i := by
  change (Fin.append (α := Space m × Space n →L[ℝ] ℝ) _ _ (Fin.natAdd m i)) _ = _
  rw [Fin.append_right]; rfl

private theorem disjoint_indices (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
  intro h; have := congrArg Fin.val h; simp at this; omega

private theorem derivative_inside {d k : ℕ} (e : Fin k → Fin d) (he : Function.Injective e)
    (f : Torus k → ℝ) (i : Fin k) (x : Torus d) :
    coordinateDerivative (fun z => f (project e z)) (e i) x = coordinateDerivative f i (project e x) := by
  unfold coordinateDerivative
  congr 1; funext r; apply congrArg f; funext j
  by_cases hj : j = i
  · subst j; simp [project]
  · simp [project,hj,he.ne hj]

private theorem derivative_outside {d k : ℕ} (e : Fin k → Fin d) (f : Torus k → ℝ)
    (j : Fin d) (hj : ∀ i, e i ≠ j) (x : Torus d) :
    coordinateDerivative (fun z => f (project e z)) j x = 0 := by
  have H (r : ℝ) : project e (Function.update x j (x j + (r : UnitAddCircle))) = project e x :=
    funext fun i => Function.update_of_ne (hj i) _ _
  simp [coordinateDerivative,H]

private def splitPoint : Torus (m+n) ≃ᵐ Torus m × Torus n :=
  (MeasurableEquiv.piCongrLeft (fun _ => UnitAddCircle) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => UnitAddCircle))

private theorem split_volume : MeasurePreserving (@splitPoint m n) volume volume :=
  (volume_measurePreserving_sumPiEquivProdPi _).comp
    ((volume_measurePreserving_piCongrLeft _ finSumFinEquiv).symm _)

private theorem integral_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus m → E) : (∫ x : Torus (m+n), f (project (Fin.castAdd n) x)) = ∫ y, f y := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by rw [AddCircle.measure_univ]; simp⟩
  have _ : IsProbabilityMeasure (volume : Measure (Torus n)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => (volume : Measure UnitAddCircle))))
  calc
    _ = ∫ z : Torus m × Torus n, f z.1 := split_volume.integral_comp' (fun z => f z.1)
    _ = _ := by rw [Measure.volume_eq_prod,integral_fun_fst,probReal_univ,one_smul]

private theorem integral_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus n → E) : (∫ x : Torus (m+n), f (project (Fin.natAdd m) x)) = ∫ y, f y := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by rw [AddCircle.measure_univ]; simp⟩
  have _ : IsProbabilityMeasure (volume : Measure (Torus m)) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin m => (volume : Measure UnitAddCircle))))
  calc
    _ = ∫ z : Torus m × Torus n, f z.2 := split_volume.integral_comp' (fun z => f z.2)
    _ = _ := by rw [Measure.volume_eq_prod,integral_fun_snd,probReal_univ,one_smul]


private def pullLeft (n : ℕ) {E : Type*} (f : Torus m → E) := fun x => f (project (Fin.castAdd n) x)
private def pullRight (m : ℕ) {E : Type*} (f : Torus n → E) := fun x => f (project (Fin.natAdd m) x)
private abbrev partialD {k : ℕ} (i : Fin k) (f : Torus k → ℝ) := coordinateDerivative f i

private theorem partialLL (i : Fin m) (f : Torus m → ℝ) :
    partialD (Fin.castAdd n i) (pullLeft n f) = pullLeft n (partialD i f) :=
  funext (derivative_inside _ (Fin.castAdd_injective _ _) f i)
private theorem partialRR (i : Fin n) (f : Torus n → ℝ) :
    partialD (Fin.natAdd m i) (pullRight m f) = pullRight m (partialD i f) :=
  funext (derivative_inside _ (Fin.natAdd_injective _ _) f i)
private theorem partialLR (i : Fin m) (f : Torus n → ℝ) :
    partialD (Fin.castAdd n i) (pullRight m f) = 0 :=
  funext (derivative_outside _ f _ (fun j => (disjoint_indices i j).symm))
private theorem partialRL (i : Fin n) (f : Torus m → ℝ) :
    partialD (Fin.natAdd m i) (pullLeft n f) = 0 :=
  funext (derivative_outside _ f _ (fun j => disjoint_indices j i))
private theorem partial_zero {k : ℕ} (i : Fin k) : partialD i (0 : Torus k → ℝ) = 0 := by
  funext x; simp [partialD,coordinateDerivative]

private theorem pressure_left (p : Torus m → ℝ) (q : Torus n → ℝ) (i : Fin m) (x : Torus (m+n)) :
    partialD (Fin.castAdd n i) (pullLeft n p + pullRight m q) x = pullLeft n (partialD i p) x := by
  rw [← partialLL]
  have hc (r : ℝ) : pullRight m q (Function.update x (Fin.castAdd n i)
      (x (Fin.castAdd n i) + (r : UnitAddCircle))) = pullRight m q x :=
    congrArg q (funext fun j => Function.update_of_ne (disjoint_indices i j).symm _ _)
  simp only [partialD,coordinateDerivative,Pi.add_apply,hc,deriv_add_const]

private theorem pressure_right (p : Torus m → ℝ) (q : Torus n → ℝ) (i : Fin n) (x : Torus (m+n)) :
    partialD (Fin.natAdd m i) (pullLeft n p + pullRight m q) x = pullRight m (partialD i q) x := by
  rw [← partialRR]
  have hc (r : ℝ) : pullLeft n p (Function.update x (Fin.natAdd m i)
      (x (Fin.natAdd m i) + (r : UnitAddCircle))) = pullLeft n p x :=
    congrArg p (funext fun j => Function.update_of_ne (disjoint_indices j i) _ _)
  simp only [partialD,coordinateDerivative,Pi.add_apply,hc,deriv_const_add]

private def component {k : ℕ} (a : Physical.Field k) (i : Fin k) := fun x => a x i

private theorem componentL (a : Physical.Field m) (b : Physical.Field n) (i : Fin m) :
    component (productField a b) (Fin.castAdd n i) = pullLeft n (component a i) :=
  funext (fun x => component_left a b x i)
private theorem componentR (a : Physical.Field m) (b : Physical.Field n) (i : Fin n) :
    component (productField a b) (Fin.natAdd m i) = pullRight m (component b i) :=
  funext (fun x => component_right a b x i)

private theorem div_product (a : Physical.Field m) (b : Physical.Field n) (x : Torus (m+n)) :
    divergence (productField a b) x = divergence a (project (Fin.castAdd n) x) +
      divergence b (project (Fin.natAdd m) x) := by
  change (∑ i, partialD i (component (productField a b) i) x) = _
  rw [Fin.sum_univ_add]
  simp only [componentL,componentR,partialLL,partialRR]
  rfl

private theorem equation_product {ν t : ℝ} {u : Physical.Velocity m} {v : Physical.Velocity n}
    {p : Pressure m} {q : Pressure n} (hu : EquationAt ν u p t) (hv : EquationAt ν v q t) :
    EquationAt ν (fun s => productField (u s) (v s)) (fun s => pullLeft n (p s) + pullRight m (q s)) t := by
  intro x i
  change derivWithin (fun s => component (productField (u s) (v s)) i x) _ _ +
    (∑ j, component (productField (u t) (v t)) j x * partialD j (component (productField (u t) (v t)) i) x) +
    partialD i (pullLeft n (p t) + pullRight m (q t)) x =
    ν * ∑ j, partialD j (partialD j (component (productField (u t) (v t)) i)) x
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.sum_univ_add,Fin.sum_univ_add (fun j => partialD j (partialD j _) x)]
    simp only [componentL,componentR,pressure_left,partialLL,partialRL,partial_zero,
      Pi.zero_apply,mul_zero,Finset.sum_const_zero,add_zero]
    exact hu _ j
  · rw [Fin.sum_univ_add,Fin.sum_univ_add (fun j => partialD j (partialD j _) x)]
    simp only [componentL,componentR,pressure_right,partialRR,partialLR,partial_zero,
      Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add]
    exact hv _ j


private theorem cont_project {k d : ℕ} (e : Fin k → Fin d) : Continuous (project e) :=
  continuous_pi fun i => continuous_apply (e i)

private theorem integrable_comp_project {k d : ℕ} {E : Type*} [NormedAddCommGroup E]
    (e : Fin k → Fin d) {f : Torus k → E} (hf : Continuous f) :
    Integrable (fun x => f (project e x)) := (hf.comp (cont_project e)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

private theorem mean_product {a : Physical.Field m} {b : Physical.Field n} (ha : Continuous a)
    (hb : Continuous b) (hA : (∫ x, a x) = 0) (hB : (∫ x, b x) = 0) :
    (∫ x, productField a b x) = 0 := by
  have hi := (integrable_comp_project (Fin.castAdd n) ha).prodMk (integrable_comp_project (Fin.natAdd m) hb)
  change (∫ x, joinCLM (a (project (Fin.castAdd n) x),b (project (Fin.natAdd m) x))) = 0
  rw [ContinuousLinearMap.integral_comp_comm joinCLM hi]
  have hPair : (∫ x : Torus (m+n), (a (project (Fin.castAdd n) x),b (project (Fin.natAdd m) x))) = 0 := by
    ext1
    · change ContinuousLinearMap.fst ℝ (Space m) (Space n) (∫ x, _) = 0
      rw [← ContinuousLinearMap.integral_comp_comm _ hi]
      change (∫ x : Torus (m+n), a (project (Fin.castAdd n) x)) = 0
      rw [integral_left,hA]
    · change ContinuousLinearMap.snd ℝ (Space m) (Space n) (∫ x, _) = 0
      rw [← ContinuousLinearMap.integral_comp_comm _ hi]
      change (∫ x : Torus (m+n), b (project (Fin.natAdd m) x)) = 0
      rw [integral_right,hB]
  rw [hPair,map_zero]

theorem admissible_product {a : Physical.Field m} {b : Physical.Field n}
    (ha : Admissible a) (hb : Admissible b) : Admissible (productField a b) := by
  refine ⟨joinCLM.contDiff.comp ((ha.1.comp (projectCLM (Fin.castAdd n)).contDiff).prodMk
    (hb.1.comp (projectCLM (Fin.natAdd m)).contDiff)),?_,?_⟩
  · intro x; rw [div_product,ha.2.1,hb.2.1,add_zero]
  · exact mean_product (PeriodicUniqueness.continuous_of_cover ha.1.continuous)
      (PeriodicUniqueness.continuous_of_cover hb.1.continuous) ha.2.2 hb.2.2

private theorem smooth_pull {k d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Fin k → Fin d) {T : ℝ} {f : ℝ → Torus k → E}
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Space k => f z.1 (quotientPoint z.2)) (Ico 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space d => f z.1 (project e (quotientPoint z.2))) (Ico 0 T ×ˢ univ) :=
  hf.comp (contDiff_fst.prodMk ((projectCLM e).contDiff.comp contDiff_snd)).contDiffOn
    (fun _ hz => ⟨hz.1,trivial⟩)

private theorem cont_slice {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T s : ℝ} {f : ℝ → Torus k → E} (hs : s ∈ Ico 0 T)
    (hf : ContDiffOn ℝ ∞ (fun z : ℝ × Space k => f z.1 (quotientPoint z.2)) (Ico 0 T ×ˢ univ)) :
    Continuous (f s) :=
  PeriodicUniqueness.continuous_of_cover (continuousOn_univ.mp (hf.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨hs,mem_univ x⟩)))

/-- The pressure of a block product is the sum of the two pressures on their blocks. -/
def productPressure (p : Pressure m) (q : Pressure n) : Pressure (m + n) :=
  fun s => pullLeft n (p s) + pullRight m (q s)

theorem classicalOn_product {ν T : ℝ} {a : Physical.Field m} {b : Physical.Field n}
    {u : Physical.Velocity m} {v : Physical.Velocity n} {p : Pressure m} {q : Pressure n}
    (hu : ClassicalOn ν a u p T) (hv : ClassicalOn ν b v q T) :
    ClassicalOn ν (productField a b) (fun s => productField (u s) (v s))
      (productPressure p q) T := by
  refine ⟨by rw [hu.initial,hv.initial],joinCLM.contDiff.comp_contDiffOn
    ((smooth_pull _ hu.smooth_velocity).prodMk (smooth_pull _ hv.smooth_velocity)),
    (smooth_pull _ hu.smooth_pressure).add (smooth_pull _ hv.smooth_pressure),
    fun t ht => equation_product (hu.equation t ht) (hv.equation t ht),?_,?_,?_⟩
  · intro t ht x; rw [div_product,hu.solenoidal t ht,hv.solenoidal t ht,add_zero]
  · intro t ht
    exact mean_product (cont_slice ht hu.smooth_velocity) (cont_slice ht hv.smooth_velocity)
      (hu.mean_zero t ht) (hv.mean_zero t ht)
  · intro t ht
    change (∫ x, p t (project (Fin.castAdd n) x) + q t (project (Fin.natAdd m) x)) = 0
    rw [integral_add (integrable_comp_project (Fin.castAdd n) (cont_slice ht hu.smooth_pressure))
      (integrable_comp_project (Fin.natAdd m) (cont_slice ht hv.smooth_pressure))]
    exact (congrArg₂ (·+·) ((integral_left (p t)).trans (hu.pressure_mean_zero t ht))
      ((integral_right (q t)).trans (hv.pressure_mean_zero t ht))).trans (add_zero 0)

theorem regular_product {ν : ℝ} {a : Physical.Field m} {b : Physical.Field n}
    (ha : Regular ν a) (hb : Regular ν b) : Regular ν (productField a b) := by
  obtain ⟨u,p,hu⟩ := ha
  obtain ⟨v,q,hv⟩ := hb
  exact ⟨_,_,fun T hT => classicalOn_product (hu T hT) (hv T hT)⟩


/-- Admissible data assembled from any finite number of consecutive independent
blocks, each with at most k coordinates. -/
inductive BlockDatum (k : ℕ) : {D : ℕ} → Physical.Field D → Prop where
  | single {d : ℕ} {a : Physical.Field d} (hd : d ≤ k) (ha : Admissible a) : BlockDatum k a
  | product {d e : ℕ} {a : Physical.Field d} {b : Physical.Field e}
      (ha : BlockDatum k a) (hb : BlockDatum k b) : BlockDatum k (productField a b)

/-- Upward implication with arbitrary block amplitudes and arbitrary total dimension. -/
theorem regular_of_blocks {k D : ℕ} {ν : ℝ} (hν : 0 ≤ ν) (hk : AllDimensions.NSE_B k ν)
    {a : Physical.Field D} (h : BlockDatum k a) : Regular ν a := by
  induction h with
  | single hd ha => exact PeriodicCylinder.nseB_of_le hd hν hk ⟨_,ha⟩
  | product _ _ ih₁ ih₂ => exact regular_product ih₁ ih₂

/-- Under lower-dimensional solvability, the native cutoff test only remains
for data outside the independent-block class. The front and approximation
inputs are required only for those data. -/
theorem nseB_iff_remaining_cutoff_tests {k D : ℕ} {ν : ℝ} (hν : 0 < ν)
    (hk : AllDimensions.NSE_B k ν)
    (inputs : ∀ a : AllDimensions.PeriodicDatum D, ¬ BlockDatum k a.val → AllDimensions.PeriodicInputs ν a) :
    AllDimensions.NSE_B D ν ↔
      ∀ (a : AllDimensions.PeriodicDatum D) (ha : ¬ BlockDatum k a.val),
        FourierFinite (inputs a ha).tower := by
  refine ⟨fun h a ha => (AllDimensions.periodic_datum hν (inputs a ha)).mp (h a),?_⟩
  intro tests a
  by_cases ha : BlockDatum k a.val
  · exact regular_of_blocks hν.le hk ha
  · exact (AllDimensions.periodic_datum hν (inputs a ha)).mpr (tests a ha)

end
end PriorityBase.PeriodicAscent
