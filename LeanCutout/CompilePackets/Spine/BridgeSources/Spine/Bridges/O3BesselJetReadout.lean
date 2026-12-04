import Spine.Bridges.O3BesselJetMultipliers
import Spine.Bridges.O3WindowWorkConvergence
import Spine.Bridges.QFAAdmissionGradient

/-!
# O3.4: exact physical readout of the Bessel jet operators

The L² and pointwise inverse Fourier jet maps agree exactly with
the literal real Schwartz fields and their coordinate derivatives.
Density then extends their agreement almost everywhere to the
closure of the compact solenoidal core in normalized Bessel
coordinates. In particular every native admissible high-order
spectral coordinate has an actual physical L² representative
for each of these pointwise readouts.

No higher weak regularity is assumed of the original energy path.
The time derivative of the moving native reference and the
identification of its smooth spatial derivatives with these
readouts are separate obligations.

Uncompiled source candidate.
-/
namespace AttackOnStokes.Bridges.O3BesselJetReadout

open MeasureTheory Set Filter FourierTransform
open scoped ENNReal FourierTransform SchwartzMap LineDeriv InnerProductSpace ContDiff Topology
open D3_QFB.EnergyPath WeakQFDimensional
open O3EuclideanCurlCore O3WeightedCompactCore O3BesselJetMultipliers
open O3SerrinHolder

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def realPart (d : ℕ) : CVec d →L[ℝ] Vec d :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi (fun i : Fin d =>
      Complex.reCLM.comp (PiLp.proj 2 (𝕜:=ℝ) (fun _ : Fin d => ℂ) i)))

@[simp] theorem realPart_complexify (d : ℕ) (u : Vec d) :
    realPart d (complexify d u)=u := by
  ext i
  rfl

def realJet {d : ℕ} (j : Option (Fin d)) (f : RTest d) : RTest d :=
  match j with
  | none => f
  | some i => LineDeriv.lineDerivOp (coordinateVector i) f

def complexJet {d : ℕ} (j : Option (Fin d)) (f : RTest d) : CTest d :=
  (realJet j f).postcompCLM (complexify d)

theorem realJet_dx {d : ℕ} (i : Fin d) (f : RTest d) (x : Vec d) :
    realJet (some i) f x=dx (euclidean d) f i x := by
  rw [realJet,SchwartzMap.lineDerivOp_apply_eq_fderiv,dx_eq_fderiv _ (f.smooth ⊤)]

private theorem complexJet_derivative {d : ℕ} (i : Fin d) (f : RTest d) :
    complexJet (some i) f =
      LineDeriv.lineDerivOp (coordinateVector i) (f.postcompCLM (complexify d)) := by
  apply SchwartzMap.ext
  intro x
  change complexify d (LineDeriv.lineDerivOp (coordinateVector i) f x) =
    LineDeriv.lineDerivOp (coordinateVector i) (f.postcompCLM (complexify d)) x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact (congrArg (fun L : Vec d →L[ℝ] CVec d => L (coordinateVector i))
    ((complexify d).hasFDerivAt.comp x (f.hasFDerivAt x)).fderiv).symm

/-- Exact angular-frequency first derivative on real physical tests. -/
theorem core_fourier_jet {d : ℕ} (j : Option (Fin d)) (f : RTest d) (ξ : Vec d) :
    (𝓕 (complexJet j f) : CTest d) ξ =
      angular d j ξ • (𝓕 (f.postcompCLM (complexify d)) : CTest d) ξ := by
  cases j with
  | none => simp [complexJet,realJet,angular]
  | some i =>
      rw [complexJet_derivative,SchwartzMap.fourier_lineDerivOp_eq,
        SchwartzMap.smul_apply,
        SchwartzMap.smulLeftCLM_apply_apply (((innerSL ℝ).flip (coordinateVector i)).hasTemperateGrowth)]
      have h : inner ℝ ξ (coordinateVector i)=ξ i := by
        simp [coordinateVector,EuclideanSpace.inner_single_right]
      rw [h,RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
      congr 1
      unfold angular
      push_cast
      ring

private theorem symbol_cancel (d : ℕ) (j : Option (Fin d)) (ξ : Vec d) (z : CVec d) :
    symbol d j ξ • (weight d (d+2) ξ • z) = angular d j ξ • z := by
  rw [RCLike.real_smul_eq_coe_smul (K:=ℂ),smul_smul]
  unfold symbol
  rw [div_mul_cancel₀ _ (by exact_mod_cast (O3BesselJetMultipliers.weight_pos d ξ).ne')]

theorem jetTwo_on_core {d : ℕ} (j : Option (Fin d)) (f : RTest d) :
    jetTwo d j (normalized d (d+2) f) = (𝓕 (complexJet j f) : CTest d).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [jetTwo_ae d j (normalized d (d+2) f),
    normalized_ae d (d+2) f,(𝓕 (complexJet j f) : CTest d).coeFn_toLp 2 volume]
    with ξ hj hn hf
  rw [hj,hn,hf,core_fourier_jet,symbol_cancel]

theorem jetOne_on_core {d : ℕ} (j : Option (Fin d)) (f : RTest d) :
    jetOne d j (normalized d (d+2) f) = (𝓕 (complexJet j f) : CTest d).toLp 1 volume := by
  apply Lp.ext
  filter_upwards [jetOne_ae d j (normalized d (d+2) f),
    normalized_ae d (d+2) f,(𝓕 (complexJet j f) : CTest d).coeFn_toLp 1 volume]
    with ξ hj hn hf
  rw [hj,hn,hf,core_fourier_jet,symbol_cancel]

theorem physicalTwo_on_core {d : ℕ} (j : Option (Fin d)) (f : RTest d) :
    physicalTwo d j (normalized d (d+2) f) = (complexJet j f).toLp 2 volume := by
  unfold physicalTwo
  rw [ContinuousLinearMap.comp_apply,jetTwo_on_core]
  change 𝓕⁻ ((𝓕 (complexJet j f) : CTest d).toLp 2 volume) =
    (complexJet j f).toLp 2 volume
  rw [SchwartzMap.toLp_fourierInv_eq,fourierInv_fourier_eq]

theorem physicalPoint_on_core {d : ℕ} (j : Option (Fin d)) (f : RTest d) (x : Vec d) :
    physicalPoint d j x (normalized d (d+2) f) = complexify d (realJet j f x) := by
  unfold physicalPoint
  rw [ContinuousLinearMap.comp_apply,jetOne_on_core,CriticalSynthesisTime.synthesis_apply]
  have H : Mejor.Fourierman.fouriermanSynthesis volume id
      ((𝓕 (complexJet j f) : CTest d).toLp 1 volume) x =
      (𝓕⁻ (𝓕 (complexJet j f) : CTest d) : CTest d) x := by
    rw [SchwartzMap.fourierInv_coe,Real.fourierInv_eq]
    unfold Mejor.Fourierman.fouriermanSynthesis
    apply integral_congr_ae
    filter_upwards [(𝓕 (complexJet j f) : CTest d).coeFn_toLp 1 volume] with ξ h
    rw [h]
    rfl
  rw [H,fourierInv_fourier_eq]
  rfl

/-- Real physical L² and pointwise readouts. -/
def realTwo (d : ℕ) (j : Option (Fin d)) : Spectrum d →L[ℝ] Field (euclidean d) :=
  ((realPart d).compLpL 2 volume).comp (physicalTwo d j)

def realPoint (d : ℕ) (j : Option (Fin d)) (x : Vec d) : Spectrum d →L[ℝ] Vec d :=
  (realPart d).comp (physicalPoint d j x)

theorem realTwo_on_core {d : ℕ} (j : Option (Fin d)) (f : RTest d) :
    realTwo d j (normalized d (d+2) f) = (realJet j f).toLp 2 volume := by
  unfold realTwo
  rw [ContinuousLinearMap.comp_apply,physicalTwo_on_core]
  apply Lp.ext
  filter_upwards [(realPart d).coeFn_compLpL ((complexJet j f).toLp 2 volume),
    (complexJet j f).coeFn_toLp 2 volume,(realJet j f).coeFn_toLp 2 volume]
    with x h1 h2 h3
  rw [h1,h2,h3]
  change realPart d (complexify d (realJet j f x))=realJet j f x
  exact realPart_complexify _ _

theorem realPoint_on_core {d : ℕ} (j : Option (Fin d)) (f : RTest d) (x : Vec d) :
    realPoint d j x (normalized d (d+2) f)=realJet j f x := by
  unfold realPoint
  rw [ContinuousLinearMap.comp_apply,physicalPoint_on_core,realPart_complexify]

/-- Every normalized spectrum in the closure of the compact core
has the same L² and pointwise representatives of all these jets.
Use L² convergence and a single a.e. convergent subsequence, not
pointwise claims about arbitrary L² representatives. -/
theorem readout_of_closure {d : ℕ} (q : Spectrum d)
    (hq : q∈closure (spectralCore d (d+2) : Set (Spectrum d)))
    (j : Option (Fin d)) :
    (fun x => realTwo d j q x) =ᵐ[volume] fun x => realPoint d j x q := by
  obtain ⟨z,hz,lim⟩ := mem_closure_iff_seq_limit.mp hq
  have H (k : ℕ) : ∃ f : RTest d, normalized d (d+2) f=z k := by
    obtain ⟨f,_,he⟩ := hz k
    exact ⟨f,he⟩
  choose f hf using H
  have l2 : Tendsto (fun k => realTwo d j (z k)) atTop (𝓝 (realTwo d j q)) :=
    (realTwo d j).continuous.continuousAt.tendsto.comp lim
  obtain ⟨seq,hseq,ae⟩ := (tendstoInMeasure_of_tendsto_Lp l2).exists_seq_tendsto_ae
  have core (k : ℕ) :
      (fun x => realTwo d j (z k) x) =ᵐ[volume] fun x => realPoint d j x (z k) := by
    rw [← hf k,realTwo_on_core]
    filter_upwards [(realJet j (f k)).coeFn_toLp 2 volume] with x hx
    rw [hx,realPoint_on_core]
  filter_upwards [ae,ae_all_iff.mpr core] with x hlim he
  have point := ((realPoint d j x).continuous.continuousAt.tendsto.comp lim).comp hseq.tendsto_atTop
  exact tendsto_nhds_unique hlim (point.congr fun k => (he (seq k)).symm)

theorem readout_native (d : ℕ) (hd : 0<d)
    (q : FourierTrace.solenoidal (FourierTrace.euclidean d))
    (j : Option (Fin d)) :
    (fun x => realTwo d j q.val x) =ᵐ[volume] fun x => realPoint d j x q.val :=
  readout_of_closure q.val (native_weighted_dense d (d+2) hd q) j

/-- One high-order norm controls every real physical jet. The
constant is uniform in the spatial evaluation point. -/
theorem common_real_bound (d : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (j : Option (Fin d)) (q : Spectrum d),
      ‖realTwo d j q‖≤C*‖q‖ ∧
      ∀ x : Vec d, ‖realPoint d j x q‖≤C*‖q‖ := by
  obtain ⟨A,hA,bound⟩ := common_bound d
  let C := 1+A*(‖(realPart d).compLpL 2 (volume : Measure (Vec d))‖+‖realPart d‖)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro j q
  have h2 : ‖(realPart d).compLpL 2 (volume : Measure (Vec d))‖*A≤C := by
    dsimp [C]
    nlinarith only [mul_nonneg hA.le (norm_nonneg (realPart d))]
  have h1 : ‖realPart d‖*A≤C := by
    dsimp [C]
    nlinarith only [mul_nonneg hA.le
      (norm_nonneg ((realPart d).compLpL 2 (volume : Measure (Vec d))))]
  constructor
  · unfold realTwo
    rw [ContinuousLinearMap.comp_apply]
    calc
      _ ≤ ‖(realPart d).compLpL 2 (volume : Measure (Vec d))‖*‖physicalTwo d j q‖ :=
        ((realPart d).compLpL 2 volume).le_opNorm _
      _ ≤ (‖(realPart d).compLpL 2 (volume : Measure (Vec d))‖*A)*‖q‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (bound j q).1 (norm_nonneg _)
      _ ≤ C*‖q‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  · intro x
    unfold realPoint
    rw [ContinuousLinearMap.comp_apply]
    calc
      _ ≤ ‖realPart d‖*‖physicalPoint d j x q‖ := (realPart d).le_opNorm _
      _ ≤ (‖realPart d‖*A)*‖q‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((bound j q).2 x) (norm_nonneg _)
      _ ≤ C*‖q‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- The literal spatial test errors are bounded in all the norms
needed by the positive-window momentum receiver. This is a genuine
physical estimate, with the original L² normalization. -/
theorem core_jet_bound (d : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ f : RTest d,
      N volume 2 (fun x => f x)≤C*‖normalized d (d+2) f‖ ∧
      (∀ i : Fin d,N volume 2 (dx (euclidean d) f i)≤C*‖normalized d (d+2) f‖) ∧
      ∀ i : Fin d,∀ x : Vec d,‖dx (euclidean d) f i x‖≤C*‖normalized d (d+2) f‖ := by
  obtain ⟨C,hC,H⟩ := common_real_bound d
  refine ⟨C,hC,fun f => ⟨?_,?_,?_⟩⟩
  have normRead (j : Option (Fin d)) :
      N volume 2 (fun x => realJet j f x)=‖realTwo d j (normalized d (d+2) f)‖ := by
    rw [realTwo_on_core,Lp.norm_def,eLpNorm_congr_ae ((realJet j f).coeFn_toLp 2 volume)] <;> rfl
  · change N volume 2 (fun x => realJet none f x)≤_
    rw [normRead]
    exact (H none (normalized d (d+2) f)).1
  · intro i
    have e : (fun x => realJet (some i) f x)=dx (euclidean d) f i :=
      funext (realJet_dx i f)
    rw [← e,normRead]
    exact (H (some i) (normalized d (d+2) f)).1
  · intro i x
    rw [← realJet_dx i f x,← realPoint_on_core]
    exact (H (some i) (normalized d (d+2) f)).2 x

/-- The comparison form needed by the moving-reference approximation:
the difference is between a literal compact test and the decoded
native reference, not between two independently chosen Fourier arrays.
The L² membership of the reference is obtained from the closure
readout before its norm is evaluated. -/
theorem native_jet_errors (d : ℕ) (hd : 0<d) :
    ∃ C : ℝ, 0<C ∧
      ∀ (q : FourierTrace.solenoidal (FourierTrace.euclidean d))
        (f : RTest d) (j : Option (Fin d)),
        MemLp (fun x => realPoint d j x q.val) 2 volume ∧
        N volume 2 (fun x => realJet j f x-realPoint d j x q.val) ≤
          C*‖normalized d (d+2) f-q.val‖ ∧
        ∀ x : Vec d, ‖realJet j f x-realPoint d j x q.val‖ ≤
          C*‖normalized d (d+2) f-q.val‖ := by
  obtain ⟨C,hC,H⟩ := common_real_bound d
  refine ⟨C,hC,?_⟩
  intro q f j
  have rep := readout_native d hd q j
  have mem : MemLp (fun x => realPoint d j x q.val) 2 volume :=
    (Lp.memLp (realTwo d j q.val)).ae_eq rep
  let w := normalized d (d+2) f-q.val
  have read : (fun x => realTwo d j w x) =ᵐ[volume]
      (fun x => realJet j f x-realPoint d j x q.val) := by
    change (fun x => realTwo d j (normalized d (d+2) f-q.val) x) =ᵐ[volume] _
    rw [map_sub,realTwo_on_core]
    filter_upwards [Lp.coeFn_sub ((realJet j f).toLp 2 volume) (realTwo d j q.val),
      (realJet j f).coeFn_toLp 2 volume,rep] with x h1 h2 h3
    rw [h1,h2,h3]
  have normRead :
      N volume 2 (fun x => realJet j f x-realPoint d j x q.val)=‖realTwo d j w‖ := by
    rw [Lp.norm_def,eLpNorm_congr_ae read] <;> rfl
  refine ⟨mem,?_,?_⟩
  · rw [normRead]
    exact (H j w).1
  · intro x
    have eq : realPoint d j x w=realJet j f x-realPoint d j x q.val := by
      unfold w
      rw [map_sub,realPoint_on_core]
    rw [← eq]
    exact (H j w).2 x

#check @native_jet_errors
#check @realTwo_on_core
#check @readout_native
#check @core_jet_bound
end
end AttackOnStokes.Bridges.O3BesselJetReadout
