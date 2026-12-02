import Spine.Bridges.M4_5
import ModifiedNSE.JointFourierSynthesis
import ModifiedNSE.FourierJetMultipliers
namespace AttackOnStokes.Bridges.M4_5T
open Set Filter MeasureTheory ModifiedNSE FourierRapid FourierTimeJets LatticeMoments
open scoped Topology ContDiff
noncomputable section
def complexCoeff {d : ℕ} (s : SobolevOrder) (u : FourierData d) : Coeff d :=
  fun k i => ⟨coefficient s u k i 0,coefficient s u k i 1⟩

private def decayRate {d : ℕ} (ν : ℝ) (k : Mode d) := ν * (2 * Real.pi)^2 * (latticeSq k : ℝ)

def heatCoeffs {d : ℕ} (ν : ℝ) (A : Coeff d) (t : ℝ) : Coeff d :=
  fun k i => (Real.exp (-(decayRate ν k) * t) : ℂ) * A k i

/-- Rapid physical Fourier decay gives all mixed derivatives of the heat
trajectory on the closed forward half-space, including the initial time. -/
theorem heatSmoothTo {d : ℕ} (ν : ℝ) (hν : 0 ≤ ν) (A : Coeff d)
    (rapid : RapidOn (fun _ => A)) (n : ℕ) : SmoothTo n (heatCoeffs ν A) := by
  have decay (k : Mode d) : 0 ≤ decayRate ν k := by
    have z : 0 ≤ latticeSq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
    unfold decayRate; positivity
  have H : RapidOn (heatCoeffs ν A) := by
    intro m
    obtain ⟨B,hB,bnd⟩ := rapid m
    refine ⟨B,hB,fun t ht k i => ?_⟩
    have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (decay k)) ht)
    simp only [heatCoeffs,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ wienerWeight m k * (1 * ‖A k i‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (weight_nonneg _ _)
      _ ≤ B := by simpa using bnd 0 le_rfl k i
  induction n with
  | zero =>
    exact ⟨H,fun k i => (show Continuous (fun t : ℝ => (Real.exp (-(decayRate ν k)*t) : ℂ) * A k i) by fun_prop).continuousOn⟩
  | succ n ih =>
    refine ⟨H,_,smoothTo_diffusive ν n ih,?_⟩
    intro k i t _
    have ht := ((Real.hasDerivAt_exp _).comp t ((hasDerivAt_id t).const_mul (-(decayRate ν k)))).ofReal_comp
    have d := (ht.mul_const (A k i)).hasDerivWithinAt (s := Ici 0)
    convert d using 1 <;> first | rfl | (simp [heatCoeffs,decayRate]; ring)

theorem heatSynthesis_smooth {d : ℕ} (ν : ℝ) (hν : 0 ≤ ν) (A : Coeff d)
    (rapid : RapidOn (fun _ => A)) (i : Fin d) :
    ContDiffOn ℝ ∞ (SpacetimeDirectional.synthesis (heatCoeffs ν A) i (fun _ => 1))
      (SpacetimeDirectional.forward d) :=
  JointFourierSynthesis.synthesis_smooth (heatSmoothTo ν hν A rapid) i (fun _ => 1) 0 1 zero_le_one
    (by intro k; simp [wienerWeight])

private theorem finiteSum_at {I : Type*} (B : I → Type*) [∀ i, NormedAddCommGroup (B i)]
    [DecidableEq I] (s : Finset I) (v : ∀ i, B i) (j : I) :
    (∑ i ∈ s, lp.single 2 i (v i) : lp B 2) j = if j ∈ s then v j else 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    change lp.single 2 i (v i) j + _ = _
    rw [ih]
    by_cases h : j = i
    · subst j; simp [hi]
    · simp [h]

/-- Every approximate forcing has a single smooth time representative at each
of its finitely many positive modes; the zero representative serves elsewhere. -/
def smoothForcings (d : ℕ) (T : ℝ) : Set (FourierForcing d T) :=
  {f | ∃ S : Finset (PositiveModes d), ∃ g : ∀ k : PositiveModes d, ℝ → transverseBlock k.val,
    (∀ k, f k =ᵐ[volume.restrict (Icc 0 T)] g k) ∧
    (∀ k, ContDiff ℝ ∞ (g k)) ∧ ∀ k ∉ S, g k = 0}

theorem smoothForcings_dense (d : ℕ) (T : ℝ) : Dense (smoothForcings d T) := by
  classical
  refine (periodicForcingDense d T).mono ?_
  rintro f ⟨S,v,good,rfl⟩
  let μ := volume.restrict (Icc 0 T)
  have pick (k : PositiveModes d) : ∃ g : ℝ → transverseBlock k.val,
      ((if k ∈ S then v k else 0) : Lp (transverseBlock k.val) 2 μ) =ᵐ[μ] g ∧ ContDiff ℝ ∞ g ∧ (k ∉ S → g = 0) := by
    by_cases hk : k ∈ S
    · obtain ⟨g,eq,_,hg⟩ := good k hk
      refine ⟨g,?_,hg,fun hn => (hn hk).elim⟩
      simpa only [if_pos hk] using eq
    · refine ⟨0,?_,contDiff_const,fun _ => rfl⟩
      simp only [if_neg hk]
      exact Lp.coeFn_zero _ _ _
  choose g eq hg hz using pick
  refine ⟨S,g,fun k => ?_,hg,hz⟩
  rw [finiteSum_at]
  exact eq k

/-- Rapid data include every finite symmetric trigonometric polynomial. -/
def smoothData (d : ℕ) (s : SobolevOrder) : Set (FourierData d) :=
  {a | RapidOn (fun _ => complexCoeff s a)}

private theorem rapid_of_finite {d : ℕ} (a : Coeff d) (S : Finset (Mode d))
    (hf : ∀ k ∉ S, ∀ i, a k i = 0) : RapidOn (fun _ => a) := by
  intro m
  let B := ∑ k ∈ S, ∑ i : Fin d, wienerWeight m k * ‖a k i‖
  have pos (k : Mode d) (i : Fin d) : 0 ≤ wienerWeight m k * ‖a k i‖ :=
    mul_nonneg (weight_nonneg _ _) (norm_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => pos k i
  refine ⟨B,hB,fun _ _ k i => ?_⟩
  by_cases hk : k ∈ S
  · exact (Finset.single_le_sum (fun j _ => pos k j) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun i _ => pos j i) hk)
  · simpa [hf k hk i] using hB

theorem smoothData_dense (d : ℕ) (s : SobolevOrder) : Dense (smoothData d s) := by
  classical
  refine (periodicDataDense d).mono ?_
  rintro a ⟨S,v,_,rfl⟩
  let L := S.image Subtype.val ∪ S.image (fun k : PositiveModes d => -k.val)
  apply rapid_of_finite _ L
  intro k hk i
  have outside (j : PositiveModes d) (hj : j ∉ S) :
      valueAt (∑ k ∈ S, lp.single 2 k (v k)) j = 0 := by
    unfold valueAt
    rw [finiteSum_at _ S v j,if_neg hj]
    rfl
  have off (b : Fin 2) : coefficient s (∑ j ∈ S, lp.single 2 j (v j)) k i b = 0 := by
    unfold coefficient
    split
    next h =>
      have hn : (⟨k,h⟩ : PositiveModes d) ∉ S := fun hm =>
        hk (Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hm))
      simp [outside _ hn]
    next h =>
      split
      next h' =>
        let j : PositiveModes d := ⟨-k,by simpa using h'⟩
        have hn : j ∉ S := fun hm => hk (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,hm,neg_neg k⟩))
        change (if b = 0 then (1:ℝ) else -1) * valueAt _ j (i,b) / _ = 0
        rw [outside j hn]
        simp
      next => rfl
  exact Complex.ext (off 0) (off 1)

/-- The full Fourier forcing, allowing arbitrary representatives of the time
classes. The negative frequency is obtained by conjugation. -/
noncomputable def unpack {d : ℕ} (s : SobolevOrder) (v : ∀ j : PositiveModes d, transverseBlock j.val)
    (k : Mode d) (i : Fin d) : ℂ := by
  classical
  let C (j : PositiveModes d) := Complex.mk ((v j).val (i,0)) ((v j).val (i,1))
  let den : ℂ := (Real.sqrt 2 * sobolevWeight s k : ℝ)
  exact if h : Encodable.encode k < Encodable.encode (-k) then C ⟨k,h⟩ / den
    else if h' : Encodable.encode (-k) < Encodable.encode k then
      star (C ⟨-k,by simpa using h'⟩) / den else 0

noncomputable def forceCoeff {d : ℕ} (s : SobolevOrder) (g : ∀ j : PositiveModes d, ℝ → transverseBlock j.val)
    (t : ℝ) : Coeff d := unpack s (fun j => g j t)

def forcedCoeffs {d : ℕ} (ν : ℝ) (g : ℝ → Coeff d) (t : ℝ) : Coeff d := fun k i =>
  (Real.exp (-(decayRate ν k) * t) : ℂ) * ∫ r in 0..t, (Real.exp (decayRate ν k * r) : ℂ) * g r k i

private theorem solutionSmooth (rate : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun t : ℝ => (Real.exp (-rate*t) : ℂ) *
      ∫ r in 0..t, (Real.exp (rate*r) : ℂ) * f r) := by
  let g (r : ℝ) := (Real.exp (rate*r) : ℂ) * f r
  have ce (l : ℝ) : ContDiff ℝ ∞ (fun r : ℝ => (Real.exp (l*r) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (show ContDiff ℝ ∞ (fun r : ℝ => Real.exp (l*r)) by fun_prop)
  have hg : ContDiff ℝ ∞ g := (ce rate).mul hf
  have der (t : ℝ) : HasDerivAt (fun v => ∫ r in 0..v, g r) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable ..)
      hg.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  have prim : ContDiff ℝ ∞ (fun t => ∫ r in 0..t, g r) := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun t => (der t).differentiableAt,?_⟩
    rwa [show deriv (fun v => ∫ r in 0..v, g r) = g from funext (fun t => (der t).deriv)]
  exact (ce (-rate)).mul prim

private theorem forceRegular {d : ℕ} (s : SobolevOrder) (g : ∀ j : PositiveModes d, ℝ → transverseBlock j.val)
    (hg : ∀ j, ContDiff ℝ ∞ (g j)) (k : Mode d) (i : Fin d) :
    ContDiff ℝ ∞ (fun t => forceCoeff s g t k i) := by
  classical
  have reg (j : PositiveModes d) (b : Fin 2) :
      ContDiff ℝ ∞ (fun t => (g j t).val (i,b)) :=
    (((EuclideanSpace.proj (𝕜 := ℝ) (i,b)) : RealBlock d →L[ℝ] ℝ).contDiff.comp (transverseBlock j.val).subtypeL.contDiff).comp (hg j)
  have both (j : PositiveModes d) : ContDiff ℝ ∞
      (fun t => Complex.mk ((g j t).val (i,0)) ((g j t).val (i,1))) := by
    have H := reg j 0
    have K := reg j 1
    rw [show (fun t => Complex.mk ((g j t).val (i,0)) ((g j t).val (i,1))) =
      fun t => ( (g j t).val (i,0) : ℂ) + ((g j t).val (i,1) : ℂ) * Complex.I from
      funext (fun t => (Complex.re_add_im _).symm)]
    exact (Complex.ofRealCLM.contDiff.comp H).add ((Complex.ofRealCLM.contDiff.comp K).mul contDiff_const)
  by_cases h : Encodable.encode k < Encodable.encode (-k)
  · simpa only [forceCoeff,unpack,dif_pos h] using (both ⟨k,h⟩).div_const _
  · by_cases h' : Encodable.encode (-k) < Encodable.encode k
    · let j : PositiveModes d := ⟨-k,by simpa using h'⟩
      have H := both j
      simp only [forceCoeff,unpack,dif_neg h,dif_pos h']
      exact (Complex.conjCLE.contDiff.comp H).div_const _
    · simp only [forceCoeff,unpack,dif_neg h,dif_neg h']; exact contDiff_const

private theorem forceOff {d : ℕ} (s : SobolevOrder) (g : ∀ j : PositiveModes d, ℝ → transverseBlock j.val)
    (S : Finset (PositiveModes d)) (off : ∀ k ∉ S, g k = 0) :
    ∀ k ∉ S.image Subtype.val ∪ S.image (fun j : PositiveModes d => -j.val), ∀ i t, forceCoeff s g t k i = 0 := by
  classical
  intro k hk i t
  unfold forceCoeff unpack
  split
  next h =>
    have hn : (⟨k,h⟩ : PositiveModes d) ∉ S := fun hm =>
      hk (Finset.mem_union_left _ (Finset.mem_image_of_mem Subtype.val hm))
    change Complex.mk ((g ⟨k,h⟩ t).val (i,0)) ((g ⟨k,h⟩ t).val (i,1)) / _ = 0
    rw [off _ hn]; exact zero_div _
  next h =>
    split
    next h' =>
      let j : PositiveModes d := ⟨-k,by simpa using h'⟩
      have hn : j ∉ S := fun hm => hk (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,hm,neg_neg k⟩))
      change star (Complex.mk ((g j t).val (i,0)) ((g j t).val (i,1))) / _ = 0
      rw [off _ hn]; change star (0:ℂ) / _ = 0; simp
    next => rfl

/-- The registered physical Fourier transform of every smooth admissible
periodic datum satisfies the rapidity condition used for fixed-trace density. -/
theorem physicalData_rapid {d : ℕ} (a : Physical.Field d) (ha : Periodic.Admissible a) :
    RapidOn (fun _ => Physical.coeff a) := by
  intro m
  let B (i : Fin d) := ∑' k, wienerWeight m k * ‖Physical.coeff a k i‖
  have pos (i : Fin d) (k : Mode d) : 0 ≤ wienerWeight m k * ‖Physical.coeff a k i‖ :=
    mul_nonneg (weight_nonneg _ _) (norm_nonneg _)
  have bp (i : Fin d) : 0 ≤ B i := tsum_nonneg (pos i)
  refine ⟨∑ i, B i,Finset.sum_nonneg (fun i _ => bp i),fun t _ k i => ?_⟩
  exact ((physical_moment_summable a ha m i).le_tsum k (fun j _ => pos i j)).trans
    (Finset.single_le_sum (fun j _ => bp j) (Finset.mem_univ i))

private theorem forcedSynthesis_smooth {d : ℕ} (ν : ℝ) (s : SobolevOrder)
    (g : ∀ j : PositiveModes d, ℝ → transverseBlock j.val)
    (S : Finset (PositiveModes d)) (hg : ∀ j, ContDiff ℝ ∞ (g j))
    (off : ∀ j ∉ S, g j = 0) (i : Fin d) :
    ContDiff ℝ ∞ (SpacetimeDirectional.synthesis (forcedCoeffs ν (forceCoeff s g)) i (fun _ => 1)) := by
  classical
  let L := S.image Subtype.val ∪ S.image (fun j : PositiveModes d => -j.val)
  have out (k : Mode d) (hk : k ∉ L) (t : ℝ) : forcedCoeffs ν (forceCoeff s g) t k i = 0 := by
    simp [forcedCoeffs,forceOff s g S off k hk i]
  have rep (z : ℝ × Periodic.Space d) :
      SpacetimeDirectional.synthesis (forcedCoeffs ν (forceCoeff s g)) i (fun _ => 1) z =
      ∑ k ∈ L, PhysicalFourierSynthesis.fourierCharacter k z.2 * forcedCoeffs ν (forceCoeff s g) z.1 k i := by
    unfold SpacetimeDirectional.synthesis PhysicalFourierSynthesis.scalar
    simp only [one_mul,PhysicalFourierSynthesis.character_eq_torus]
    exact tsum_eq_sum fun k hk => by rw [out k hk, mul_zero]
  rw [funext rep]
  apply ContDiff.sum
  intro k _
  exact ((PhysicalFourierSynthesis.fourierCharacter_contDiff k).comp contDiff_snd).mul
    ((solutionSmooth _ _ (forceRegular s g hg k i)).comp contDiff_fst)

def physicalPath {d : ℕ} (ν : ℝ) (s : SobolevOrder) (a : FourierData d)
    (g : ∀ j : PositiveModes d, ℝ → transverseBlock j.val) (i : Fin d) (z : ℝ × Periodic.Space d) : ℂ :=
  SpacetimeDirectional.synthesis (heatCoeffs ν (complexCoeff s a)) i (fun _ => 1) z +
  SpacetimeDirectional.synthesis (forcedCoeffs ν (forceCoeff s.forcingOrder g)) i (fun _ => 1) z

def physicalSmooth {d : ℕ} (ν : ℝ) (s : SobolevOrder) (T : ℝ) (a : FourierData d) (f : FourierForcing d T) : Prop :=
  ∃ g : ∀ j : PositiveModes d, ℝ → transverseBlock j.val,
    (∀ j, f j =ᵐ[volume.restrict (Icc 0 T)] g j) ∧ ∀ i,
      ContDiffOn ℝ ∞ (physicalPath ν s a g i) (Icc 0 T ×ˢ univ)

theorem smoothStokes {d : ℕ} (ν : ℝ) (s : SobolevOrder) (T : ℝ) (hν : 0 ≤ ν) (a : FourierData d)
    (ha : a ∈ smoothData d s) (f : FourierForcing d T) (hf : f ∈ smoothForcings d T) :
    physicalSmooth ν s T a f := by
  obtain ⟨S,g,rep,reg,off⟩ := hf
  refine ⟨g,rep,fun i => ?_⟩
  exact ((heatSynthesis_smooth ν hν (complexCoeff s a) ha i).mono (fun z hz => ⟨hz.1.1,hz.2⟩)).add
    (forcedSynthesis_smooth ν s.forcingOrder g S reg off i).contDiffOn

/-- The physical path has exactly its specified Fourier trace at time zero. -/
theorem physicalPath_initial {d : ℕ} (ν : ℝ) (s : SobolevOrder) (a : FourierData d)
    (g : ∀ j : PositiveModes d, ℝ → transverseBlock j.val) (i : Fin d) (x : Periodic.Space d) :
    physicalPath ν s a g i (0,x) = PhysicalFourierSynthesis.scalar
      (fun k => complexCoeff s a k i) (Periodic.quotientPoint x) := by
  simp [physicalPath,SpacetimeDirectional.synthesis,heatCoeffs,forcedCoeffs,PhysicalFourierSynthesis.scalar]

/-- The Duhamel readout is independent of every time representative on the
physical slab. Only equality almost everywhere is required of the forcing. -/
theorem physicalPath_rep {d : ℕ} (ν : ℝ) (s : SobolevOrder) (T : ℝ) (a : FourierData d)
    (g h : ∀ j : PositiveModes d, ℝ → transverseBlock j.val)
    (eq : ∀ j, g j =ᵐ[volume.restrict (Icc 0 T)] h j) (i : Fin d)
    (z : ℝ × Periodic.Space d) (ht : z.1 ∈ Icc 0 T) :
    physicalPath ν s a g i z = physicalPath ν s a h i z := by
  let : Countable (PositiveModes d) := by unfold PositiveModes; infer_instance
  have same (k : Mode d) : forcedCoeffs ν (forceCoeff s.forcingOrder g) z.1 k i =
      forcedCoeffs ν (forceCoeff s.forcingOrder h) z.1 k i := by
    unfold forcedCoeffs
    congr 1
    apply intervalIntegral.integral_congr_ae
    have common : ∀ᵐ r : ℝ, r ∈ Icc 0 T → ∀ j, g j r = h j r := by
      have all := (ae_all_iff (μ := volume.restrict (Icc 0 T))).2 eq
      exact (ae_restrict_iff' measurableSet_Icc).mp all
    filter_upwards [common] with r hr hrt
    rw [uIoc_of_le ht.1] at hrt
    have atR := hr ⟨hrt.1.le,hrt.2.trans ht.2⟩
    have swap : (fun j : PositiveModes d => g j r) = (fun j : PositiveModes d => h j r) := funext atR
    exact congrArg (fun v => (Real.exp (decayRate ν k * r) : ℂ) * unpack s.forcingOrder v k i) swap
  unfold physicalPath SpacetimeDirectional.synthesis
  congr 2
  funext k
  rw [same]


section DomainAdapter
variable {A F X : Type*} [NormedAddCommGroup A] [NormedAddCommGroup F] [NormedAddCommGroup X]

def graphDensity (ν : ℝ) (e : X ≃ₜ A × F) (D : Set A) (C : Set F) (P : Set X) : Prop :=
  let ctx : Context A F X := ⟨D,C,P,fun u => (e u).1,fun a f => e.symm (a,f),ν⟩
  conclusion ctx ∧ Dense P ∧ ∀ a ∈ D, ∀ f ∈ C, e.symm (a,f) ∈ P ∧ (e (e.symm (a,f))).1 = a

private theorem coordinateConclusion (ν : ℝ) (e : X ≃ₜ A × F) (D : Set A) (C : Set F) (P : Set X)
    (hd : Dense D) (hc : Dense C) (lift : ∀ a ∈ D, ∀ f ∈ C, e.symm (a,f) ∈ P)
    (distLaw : ∀ a b : A, ∀ f g : F, ‖e.symm (a,f) - e.symm (b,g)‖^2 = ‖a-b‖^2 + ‖f-g‖^2 / ν) :
    graphDensity ν e D C P := by
  refine ⟨⟨⟨hd,hc⟩,?_,?_⟩,?_,fun a ha f hf => ⟨lift a ha f hf,congrArg Prod.fst (e.apply_symm_apply _)⟩⟩
  · intro a f b g ha hf
    exact ⟨fun n => distLaw (a n) b (f n) g,e.symm.continuous.continuousAt.tendsto.comp (ha.prodMk_nhds hf)⟩
  · intro a ha
    apply Subset.antisymm
    · exact closure_minimal (fun _ hx => hx.2) (isClosed_eq (continuous_fst.comp e.continuous) continuous_const)
    · intro u hu
      have tr : (e u).1 = a := hu
      obtain ⟨f,hf,limf⟩ := mem_closure_iff_seq_limit.mp (hc (e u).2)
      refine mem_closure_iff_seq_limit.mpr ⟨fun n => e.symm (a,f n),?_,?_⟩
      · intro n; exact ⟨lift _ ha _ (hf n), congrArg Prod.fst (e.apply_symm_apply _)⟩
      · have lim := e.symm.continuous.continuousAt.tendsto.comp ((tendsto_const_nhds (x := a)).prodMk_nhds limf)
        simpa [Function.comp_def,← tr] using lim
  · intro u
    have hu := mem_closure_image (f := e.symm) e.symm.continuous.continuousAt ((hd.prod hc) (e u))
    rw [e.symm_apply_apply] at hu
    exact closure_mono (by rintro x ⟨⟨a,f⟩,h,rfl⟩; exact lift a h.1 f h.2) hu
end DomainAdapter

section Graph
variable {d : ℕ} {T : ℝ} {X : Type*} [NormedAddCommGroup X]

/-- Approximation in the registered physical Stokes graph and its exact weighted
coordinate metric, with joint smoothness of the reference paths at the initial trace. -/
theorem periodicConclusion (ν : ℝ) (s : SobolevOrder) (hν : 0 < ν)
    (e : X ≃ₜ FourierData d × FourierForcing d T)
    (metric : ∀ a b : FourierData d, ∀ f g : FourierForcing d T,
      ‖e.symm (a,f) - e.symm (b,g)‖^2 = ‖a-b‖^2 + ‖f-g‖^2 / ν) :
    graphDensity ν e (smoothData d s) (smoothForcings d T)
      {u : X | physicalSmooth (d := d) ν s T (e u).1 (e u).2} := by
  let P (u : X) := physicalSmooth (d := d) ν s T (e u).1 (e u).2
  have lift (a : FourierData d) (ha : a ∈ smoothData d s) (f : FourierForcing d T)
      (hf : f ∈ smoothForcings d T) : P (e.symm (a,f)) := by
    change physicalSmooth (d := d) ν s T (e (e.symm (a,f))).1 (e (e.symm (a,f))).2
    rw [e.apply_symm_apply]
    exact smoothStokes (d := d) ν s T hν.le a ha f hf
  exact @coordinateConclusion (FourierData d) (FourierForcing d T) X _ _ _ ν e
    (smoothData d s) (smoothForcings d T) P (smoothData_dense d s) (smoothForcings_dense d T) lift metric

end Graph

#print axioms periodicConclusion
end
end AttackOnStokes.Bridges.M4_5T
