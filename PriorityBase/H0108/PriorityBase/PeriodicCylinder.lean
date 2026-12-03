import ModifiedNSE.AllDimensions
import PriorityBase.PeriodicClassicalUniqueness

/-! Cylindrical data and solutions on consecutive unit tori. Coordinate zero
is the additional periodic variable. All equations use the native operators. -/

namespace PriorityBase.PeriodicCylinder
open ModifiedNSE ModifiedNSE.Periodic Set MeasureTheory
open scoped ContDiff ENNReal
noncomputable section
variable {d : ℕ}

def basePoint (x : Torus (d+1)) : Torus d := fun i => x i.succ
def sectionPoint (x : Torus d) : Torus (d+1) := Fin.cons 0 x
def baseVector (v : Space (d+1)) : Space d := WithLp.toLp 2 (fun i => v i.succ)
def liftVector (v : Space d) : Space (d+1) := WithLp.toLp 2 (Fin.cons 0 (fun i => v i))
def liftField (a : Physical.Field d) : Physical.Field (d+1) := fun x => liftVector (a (basePoint x))

@[simp] theorem base_section (x : Torus d) : basePoint (sectionPoint x) = x := rfl
@[simp] theorem base_lift (v : Space d) : baseVector (liftVector v) = v := rfl
@[simp] theorem quotient_base (x : Space (d+1)) :
    basePoint (quotientPoint x) = quotientPoint (baseVector x) := rfl
@[simp] theorem quotient_lift (x : Space d) :
    quotientPoint (liftVector x) = sectionPoint (quotientPoint x) := by
  funext i; refine Fin.cases ?_ (fun _ => rfl) i; change ((0 : ℝ) : UnitAddCircle) = 0; simp

private def baseCLM : Space (d+1) →L[ℝ] Space d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => PiLp.proj 2 (fun _ : Fin (d+1) => ℝ) i.succ)
private def liftCLM : Space d →L[ℝ] Space (d+1) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (d+1) => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi (Fin.cons 0 fun i => PiLp.proj 2 (fun _ : Fin d => ℝ) i))

private theorem contDiff_base : ContDiff ℝ ∞ (@baseVector d) := baseCLM.contDiff
private theorem liftCLM_apply (v : Space d) : liftCLM v = liftVector v := by
  ext i; exact Fin.cases rfl (fun _ => rfl) i

private theorem contDiff_lift : ContDiff ℝ ∞ (@liftVector d) := by
  rw [← funext liftCLM_apply]; exact liftCLM.contDiff

private theorem integral_base {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus d → E) : (∫ x : Torus (d+1), f (basePoint x)) = ∫ y, f y := by
  let _ : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    ⟨by rw [AddCircle.measure_univ]; simp⟩
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (d+1) => UnitAddCircle) 0).integral_comp'
    (fun z => f z.2)
  change (∫ x : Torus (d+1), f (basePoint x)) = _
  calc
    _ = ∫ z : UnitAddCircle × Torus d, f z.2 := by
      convert h using 1
      apply integral_congr_ae
      filter_upwards with x
      exact congrArg f (funext fun i => by simp [basePoint,MeasurableEquiv.piFinSuccAbove,Fin.tail])
    _ = _ := by rw [Measure.volume_eq_prod]; simpa using (integral_fun_snd (μ := (volume : Measure UnitAddCircle))
      (ν := (volume : Measure (Torus d))) f)

private theorem update_base_zero (x : Torus (d+1)) (v : UnitAddCircle) :
    basePoint (Function.update x 0 v) = basePoint x := by
  funext i; simp [basePoint]
private theorem update_base_succ (x : Torus (d+1)) (j : Fin d) (v : UnitAddCircle) :
    basePoint (Function.update x j.succ v) = Function.update (basePoint x) j v := by
  funext i
  by_cases h : i = j <;> simp [basePoint,h]

private theorem derivative_zero (f : Torus d → ℝ) (x : Torus (d+1)) :
    coordinateDerivative (fun y => f (basePoint y)) 0 x = 0 := by
  simp [coordinateDerivative,update_base_zero]
private theorem derivative_succ (f : Torus d → ℝ) (x : Torus (d+1)) (i : Fin d) :
    coordinateDerivative (fun y => f (basePoint y)) i.succ x =
      coordinateDerivative f i (basePoint x) := by
  simp [coordinateDerivative,update_base_succ,basePoint]

private theorem divergence_lift (a : Physical.Field d) (x : Torus (d+1)) :
    divergence (liftField a) x = divergence a (basePoint x) := by
  unfold divergence
  rw [Fin.sum_univ_succ]
  change coordinateDerivative (fun _ => (0 : ℝ)) 0 x + _ = _
  simp only [coordinateDerivative,deriv_const,zero_add]
  exact Finset.sum_congr rfl fun i _ => derivative_succ (fun y => a y i) x i

private theorem mean_zero_lift {a : Physical.Field d} (ha : Continuous a) (hm : (∫ x, a x) = 0) :
    (∫ x, liftField a x) = 0 := by
  have hi : Integrable a := ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [show (∫ x, liftField a x) = ∫ x, liftVector (a x) from integral_base (fun x => liftVector (a x))]
  simpa only [← liftCLM_apply,hm,map_zero] using liftCLM.integral_comp_comm hi

theorem admissible_lift {a : Physical.Field d} (ha : Admissible a) : Admissible (liftField a) :=
  ⟨contDiff_lift.comp (ha.1.comp contDiff_base),fun x => (divergence_lift a x).trans (ha.2.1 _),
    mean_zero_lift (PeriodicUniqueness.continuous_of_cover ha.1.continuous) ha.2.2⟩

/-- The extra equation is zero and the remaining component equations are
exactly those on the base torus. This holds for the native derivative at t=0. -/
theorem equationAt_lift_iff {ν t : ℝ} (u : Physical.Velocity d) (p : Pressure d) :
    EquationAt ν (fun s => liftField (u s)) (fun s x => p s (basePoint x)) t ↔
      EquationAt ν u p t := by
  have act (x : Torus (d+1)) (i : Fin d) :
      (∑ j, liftField (u t) x j * coordinateDerivative
        (fun y => liftField (u t) y i.succ) j x) =
        ∑ j, u t (basePoint x) j * coordinateDerivative (fun y => u t y i) j (basePoint x) := by
    rw [Fin.sum_univ_succ]
    change 0 * _ + _ = _
    rw [zero_mul,zero_add]
    exact Finset.sum_congr rfl (fun j _ => congrArg (u t (basePoint x) j * ·)
      (derivative_succ (fun y => u t y i) x j))
  have lap (x : Torus (d+1)) (i : Fin d) :
      (∑ j, coordinateDerivative (fun y => coordinateDerivative
        (fun z => liftField (u t) z i.succ) j y) j x) =
      ∑ j, coordinateDerivative (fun y => coordinateDerivative (fun z => u t z i) j y) j (basePoint x) := by
    change (∑ j, coordinateDerivative (fun y => coordinateDerivative
      (fun z => (fun b => u t b i) (basePoint z)) j y) j x) = _
    rw [Fin.sum_univ_succ]
    have hz : (fun y => coordinateDerivative (fun z => u t (basePoint z) i) 0 y) = fun _ => 0 :=
      funext (fun y => derivative_zero (fun b => u t b i) y)
    rw [hz,show coordinateDerivative (fun _ => (0 : ℝ)) 0 x = 0 by simp [coordinateDerivative],zero_add]
    apply Finset.sum_congr rfl
    intro j _
    rw [show (fun y => coordinateDerivative (fun z => u t (basePoint z) i) j.succ y) =
      fun y => coordinateDerivative (fun z => u t z i) j (basePoint y) from
        funext (fun y => derivative_succ (fun z => u t z i) y j)]
    exact derivative_succ _ x j
  constructor
  · intro h x i
    have H := h (sectionPoint x) i.succ
    rw [act,lap,derivative_succ,base_section] at H
    exact H
  · intro h x j
    refine Fin.cases ?_ (fun i => ?_) j
    · change derivWithin (fun _ => (0 : ℝ)) _ _ + (∑ j, _ * coordinateDerivative
        (fun _ => (0 : ℝ)) j x) + _ = ν * ∑ j, coordinateDerivative
        (fun y => coordinateDerivative (fun _ => (0 : ℝ)) j y) j x
      rw [derivative_zero]
      simp [coordinateDerivative]
    · rw [act,lap,derivative_succ]
      exact h (basePoint x) i

private theorem cont_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → Torus d → E} {t T : ℝ} (ht : t ∈ Ico 0 T)
    (hu : ContDiffOn ℝ ∞ (fun z : ℝ × Space d => v z.1 (quotientPoint z.2))
      (Ico 0 T ×ˢ univ)) : Continuous (v t) := by
  apply PeriodicUniqueness.continuous_of_cover
  exact continuousOn_univ.mp (hu.continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨ht,mem_univ x⟩))

theorem classicalOn_lift {ν T : ℝ} {a : Physical.Field d} {u : Physical.Velocity d} {p : Pressure d}
    (h : ClassicalOn ν a u p T) :
    ClassicalOn ν (liftField a) (fun s => liftField (u s)) (fun s x => p s (basePoint x)) T := by
  have base : ContDiff ℝ ∞ (fun z : ℝ × Space (d+1) => (z.1,baseVector z.2)) :=
    contDiff_fst.prodMk (contDiff_base.comp contDiff_snd)
  have maps : MapsTo (fun z : ℝ × Space (d+1) => (z.1,baseVector z.2)) (Ico 0 T ×ˢ univ)
      (Ico 0 T ×ˢ univ) := fun _ hz => ⟨hz.1, trivial⟩
  refine ⟨congrArg liftField h.initial,contDiff_lift.comp_contDiffOn
    (h.smooth_velocity.comp base.contDiffOn maps),h.smooth_pressure.comp base.contDiffOn maps,
    fun t ht => (equationAt_lift_iff u p).mpr (h.equation t ht),?_,?_,?_⟩
  · intro t ht x
    exact (divergence_lift _ x).trans (h.solenoidal t ht _)
  · intro t ht
    exact mean_zero_lift (cont_slice ht h.smooth_velocity) (h.mean_zero t ht)
  · intro t ht
    exact (integral_base (p t)).trans (h.pressure_mean_zero t ht)

theorem regular_lift {ν : ℝ} {a : Physical.Field d} (h : Regular ν a) : Regular ν (liftField a) := by
  obtain ⟨u,p,h⟩ := h
  exact ⟨fun s => liftField (u s),fun s x => p s (basePoint x),fun T hT => classicalOn_lift (h T hT)⟩


private theorem derivative_translate (f : Torus (d+1) → ℝ) (b x : Torus (d+1)) (j : Fin (d+1)) :
    coordinateDerivative (fun y => f (y+b)) j x = coordinateDerivative f j (x+b) := by
  unfold coordinateDerivative
  congr 1
  funext r
  apply congrArg f
  funext i
  by_cases h : i = j <;> simp [h,Pi.add_apply,add_right_comm]

private theorem classical_translate {ν T : ℝ} {a : Physical.Field (d+1)}
    {u : Physical.Velocity (d+1)} {p : Pressure (d+1)} (h : ClassicalOn ν a u p T)
    (b : Torus (d+1)) : ClassicalOn ν (fun x => a (x+b)) (fun s x => u s (x+b)) (fun s x => p s (x+b)) T := by
  choose v hv using (fun i => QuotientAddGroup.mk_surjective (b i))
  let z : Space (d+1) := WithLp.toLp 2 v
  have hadd (x : Space (d+1)) : quotientPoint (x+z) = quotientPoint x+b := by
    funext i
    change ((x i + v i : ℝ) : UnitAddCircle) = _ + b i
    rw [AddCircle.coe_add]; exact congrArg (_ + ·) (hv i)
  have hc : ContDiff ℝ ∞ (fun w : ℝ × Space (d+1) => (w.1,w.2+z)) :=
    contDiff_fst.prodMk (contDiff_snd.add contDiff_const)
  have hm : MapsTo (fun w : ℝ × Space (d+1) => (w.1,w.2+z)) (Ico 0 T ×ˢ univ)
      (Ico 0 T ×ˢ univ) := fun _ hw => ⟨hw.1,trivial⟩
  refine ⟨congrArg (fun f : Physical.Field (d+1) => fun x => f (x+b)) h.initial,?_,?_,?_,?_,?_,?_⟩
  · exact (h.smooth_velocity.comp hc.contDiffOn hm).congr (fun w _ => congrArg (u w.1) (hadd w.2).symm)
  · exact (h.smooth_pressure.comp hc.contDiffOn hm).congr (fun w _ => congrArg (p w.1) (hadd w.2).symm)
  · intro s hs x i
    have d1 (i j : Fin (d+1)) (y : Torus (d+1)) := derivative_translate (fun q => u s q i) b y j
    have d2 (j : Fin (d+1)) : coordinateDerivative
        (fun y => coordinateDerivative (fun z => u s (z+b) i) j y) j x =
        coordinateDerivative (fun y => coordinateDerivative (fun z => u s z i) j y) j (x+b) := by
      rw [funext (d1 i j)]
      exact derivative_translate _ b x j
    change _ + (∑ j, u s (x+b) j * coordinateDerivative (fun z => u s (z+b) i) j x) +
      coordinateDerivative (fun z => p s (z+b)) i x = _ * (∑ j, _)
    rw [Finset.sum_congr rfl (fun j _ => d2 j),derivative_translate (p s) b x i,
      Finset.sum_congr rfl (fun j _ => congrArg (u s (x+b) j * ·) (d1 i j x))]
    exact h.equation s hs (x+b) i
  · intro s hs x
    exact (Finset.sum_congr rfl fun i _ => derivative_translate (fun y => u s y i) b x i).trans
      (h.solenoidal s hs (x+b))
  · intro s hs; exact (integral_add_right_eq_self (u s) b).trans (h.mean_zero s hs)
  · intro s hs; exact (integral_add_right_eq_self (p s) b).trans (h.pressure_mean_zero s hs)

/-- A native classical evolution from a lifted datum is constant in the extra
coordinate, for both the velocity and the normalized pressure. -/
theorem cylinder_invariant {ν T : ℝ} (hν : 0 ≤ ν) {a : Physical.Field d}
    {u : Physical.Velocity (d+1)} {p : Pressure (d+1)} (h : ClassicalOn ν (liftField a) u p T)
    {t : ℝ} (ht : t ∈ Ico 0 T) (x : Torus (d+1)) :
    u t x = u t (sectionPoint (basePoint x)) ∧ p t x = p t (sectionPoint (basePoint x)) := by
  let y := sectionPoint (basePoint x)
  let b := x-y
  have hb (z : Torus (d+1)) : basePoint (z+b) = basePoint z := by
    funext i; change z i.succ + (x i.succ - x i.succ) = _; simp [basePoint]
  have ha : (fun z => liftField a (z+b)) = liftField a := by
    funext z; simp [liftField,hb]
  have H := classical_translate h b
  rw [ha] at H
  have U := congrFun (PeriodicUniqueness.velocity_eq hν H h ht) y
  have P := congrFun (PeriodicUniqueness.pressure_eq hν H h ht) y
  simpa only [b,add_sub_cancel] using And.intro U P


/-- Restrict to the zero transverse slice and retain the base velocity components. -/
def restrictField (v : Physical.Field (d+1)) : Physical.Field d := fun x => baseVector (v (sectionPoint x))

theorem classicalOn_descend {ν T : ℝ} (hν : 0 ≤ ν) {a : Physical.Field d}
    {u : Physical.Velocity (d+1)} {p : Pressure (d+1)}
    (h : ClassicalOn ν (liftField a) u p T) :
    ClassicalOn ν a (fun s => restrictField (u s)) (fun s x => p s (sectionPoint x)) T := by
  have hc : ContDiff ℝ ∞ (fun w : ℝ × Space d => (w.1,liftVector w.2)) :=
    contDiff_fst.prodMk (contDiff_lift.comp contDiff_snd)
  have hm : MapsTo (fun w : ℝ × Space d => (w.1,liftVector w.2)) (Ico 0 T ×ˢ univ)
      (Ico 0 T ×ˢ univ) := fun _ hw => ⟨hw.1,trivial⟩
  have coord {s : ℝ} (hs : s ∈ Ico 0 T) (i : Fin (d+1)) :
      (fun z => u s z i) = fun z => u s (sectionPoint (basePoint z)) i :=
    funext fun z => congrArg (fun v : Space (d+1) => v i) (cylinder_invariant hν h hs z).1
  have pres {s : ℝ} (hs : s ∈ Ico 0 T) :
      p s = fun z => p s (sectionPoint (basePoint z)) := funext fun z => (cylinder_invariant hν h hs z).2
  have zeroD {s : ℝ} (hs : s ∈ Ico 0 T) (i : Fin (d+1)) (x : Torus (d+1)) :
      coordinateDerivative (fun z => u s z i) 0 x = 0 := by
    rw [coord hs i]; exact derivative_zero (fun z => u s (sectionPoint z) i) x
  have succD {s : ℝ} (hs : s ∈ Ico 0 T) (i : Fin (d+1)) (j : Fin d) (x : Torus (d+1)) :
      coordinateDerivative (fun z => u s z i) j.succ x =
        coordinateDerivative (fun z => u s (sectionPoint z) i) j (basePoint x) := by
    conv_lhs => rw [coord hs i]
    exact derivative_succ (fun z => u s (sectionPoint z) i) x j
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.initial]; rfl
  · exact (contDiff_base.comp_contDiffOn (h.smooth_velocity.comp hc.contDiffOn hm)).congr
      (fun z _ => by simp [restrictField,Function.comp_def])
  · exact (h.smooth_pressure.comp hc.contDiffOn hm).congr (fun z _ => by simp)
  · intro s hs x i
    let y := sectionPoint x
    have H := h.equation s hs y i.succ
    have adv : (∑ j, u s y j * coordinateDerivative (fun z => u s z i.succ) j y) =
        ∑ j, restrictField (u s) x j * coordinateDerivative (fun z => restrictField (u s) z i) j x := by
      rw [Fin.sum_univ_succ,zeroD hs,mul_zero,zero_add]
      exact Finset.sum_congr rfl fun j _ => congrArg (u s y j.succ * ·) (succD hs i.succ j y)
    have lap : (∑ j, coordinateDerivative (fun z => coordinateDerivative
        (fun l => u s l i.succ) j z) j y) = ∑ j, coordinateDerivative (fun z =>
        coordinateDerivative (fun l => restrictField (u s) l i) j z) j x := by
      rw [Fin.sum_univ_succ,funext (zeroD hs i.succ)]
      simp only [show coordinateDerivative (fun _ => (0 : ℝ)) 0 y = 0 by simp [coordinateDerivative],zero_add]
      apply Finset.sum_congr rfl
      intro j _
      rw [funext (succD hs i.succ j)]
      exact derivative_succ _ y j
    have grad : coordinateDerivative (p s) i.succ y = coordinateDerivative (fun z => p s (sectionPoint z)) i x := by
      conv_lhs => rw [pres hs]
      exact derivative_succ (fun z => p s (sectionPoint z)) y i
    rw [adv,lap,grad] at H
    exact H
  · intro s hs x
    have H := h.solenoidal s hs (sectionPoint x)
    unfold divergence at H ⊢
    rw [Fin.sum_univ_succ,zeroD hs,zero_add] at H
    exact (Finset.sum_congr rfl (fun j _ => succD hs j.succ j (sectionPoint x))).symm.trans H
  · intro s hs
    have hi : Integrable (u s) := (cont_slice hs h.smooth_velocity).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    have eq : (fun x => baseCLM (u s x)) = fun x => restrictField (u s) (basePoint x) :=
      funext fun x => congrArg baseVector (cylinder_invariant hν h hs x).1
    have H := baseCLM.integral_comp_comm hi
    rw [h.mean_zero s hs,map_zero,eq,integral_base] at H
    exact H
  · intro s hs
    have H := h.pressure_mean_zero s hs
    rw [pres hs,integral_base (fun x => p s (sectionPoint x))] at H
    exact H

/-- A lifted maximal solution has exactly the original lifetime. Any competing
higher-dimensional extension descends on the same window. -/
theorem maximalFront_lift {ν : ℝ} (hν : 0 ≤ ν) {a : Physical.Field d}
    {u : Physical.Velocity d} {p : Pressure d} {τ : ℝ≥0∞} (h : MaximalFront ν a u p τ) :
    MaximalFront ν (liftField a) (fun s => liftField (u s)) (fun s x => p s (basePoint x)) τ :=
  ⟨h.positive,fun T hT hτ => classicalOn_lift (h.classical T hT hτ),
    fun T _ _ hT window => h.maximal T _ _ hT (classicalOn_descend hν window)⟩

/-- Per-datum equivalence for the unforced periodic NSE on a unit-torus cylinder. -/
theorem regular_lift_iff {ν : ℝ} (hν : 0 ≤ ν) (a : Physical.Field d) :
    Regular ν (liftField a) ↔ Regular ν a := by
  refine ⟨?_,regular_lift⟩
  rintro ⟨u,p,h⟩
  exact ⟨fun s => restrictField (u s),fun s x => p s (sectionPoint x),
    fun T hT => classicalOn_descend hν (h T hT)⟩

theorem nseB_succ_imp {ν : ℝ} (hν : 0 ≤ ν) :
    AllDimensions.NSE_B (d+1) ν → AllDimensions.NSE_B d ν :=
  fun H a => (regular_lift_iff hν a.val).mp (H ⟨_,admissible_lift a.property⟩)

/-- Universal periodic solvability descends to every lower dimension
at the same viscosity, hence failure propagates upwards by contraposition. -/
theorem nseB_of_le {k D : ℕ} (hkD : k ≤ D) {ν : ℝ} (hν : 0 ≤ ν) :
    AllDimensions.NSE_B D ν → AllDimensions.NSE_B k ν := by
  induction hkD with
  | refl => exact id
  | step _ ih => exact fun h => ih (nseB_succ_imp hν h)

end
end PriorityBase.PeriodicCylinder
