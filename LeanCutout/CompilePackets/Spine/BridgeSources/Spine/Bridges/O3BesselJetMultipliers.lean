import Spine.Bridges.O3WeightedCompactCore
import Spine.Bridges.CriticalSynthesisTime
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Function.Holder

/-!
# O3.4: bounded Bessel-coordinate maps for physical jets

Use the native order 2(d+2) normalized Fourier chart. The zeroth
and first derivative symbols, divided by its Bessel weight, belong
to both L-infinity and L². Multiplication therefore maps the
normalized L² spectrum continuously into L² and L¹. The latter
controls uniform physical inverse Fourier synthesis.

This is a nonsharp choice of order. It retains all frequencies,
including arbitrarily small whole-space frequencies, and uses the
exact 2π convention of the native chart. No Sobolev embedding is
assumed. Identification with the reference's actual jets is a
separate bridge. Uncompiled source candidate.
-/
namespace AttackOnStokes.Bridges.O3BesselJetMultipliers
open MeasureTheory Set Filter FourierTransform
open scoped ENNReal FourierTransform SchwartzMap InnerProductSpace Topology
open D3_QFB.EnergyPath O3WeightedCompactCore
open Mejor.Fourierman

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev CVec (d : ℕ) := FourierTrace.Velocity d
abbrev FreqL1 (d : ℕ) := Lp (CVec d) 1 (volume : Measure (Vec d))

def base (d : ℕ) (ξ : Vec d) : ℝ := (FourierTrace.euclidean d).m ξ

theorem base_one (d : ℕ) (ξ : Vec d) : 1 ≤ base d ξ :=
  (FourierTrace.euclidean d).one_le ξ

theorem base_pos (d : ℕ) (ξ : Vec d) : 0 < base d ξ :=
  zero_lt_one.trans_le (base_one d ξ)

theorem base_continuous (d : ℕ) : Continuous (base d) := by
  change Continuous (fun ξ : Vec d => 1+4*Real.pi^2*‖ξ‖^2)
  fun_prop

theorem radial_le_base (d : ℕ) (ξ : Vec d) :
    2*Real.pi*‖ξ‖ ≤ base d ξ := by
  change 2*Real.pi*‖ξ‖ ≤ 1+4*Real.pi^2*‖ξ‖^2
  nlinarith only [sq_nonneg (2*Real.pi*‖ξ‖-1/2)]

theorem norm_le_two_base (d : ℕ) (ξ : Vec d) :
    1+‖ξ‖ ≤ 2*base d ξ := by
  have H : ‖ξ‖^2 ≤ 4*Real.pi^2*‖ξ‖^2 :=
    le_mul_of_one_le_left (sq_nonneg _) FourierScale.one_le_four_pi_sq
  change 1+‖ξ‖ ≤ 2*(1+4*Real.pi^2*‖ξ‖^2)
  nlinarith only [H,sq_nonneg (‖ξ‖-1/2)]

def decay (d : ℕ) (ξ : Vec d) : ℝ := (base d ξ^(d+1))⁻¹

theorem decay_continuous (d : ℕ) : Continuous (decay d) :=
  ((base_continuous d).pow (d+1)).inv₀
    (fun ξ => pow_ne_zero _ (base_pos d ξ).ne')

theorem decay_bounds (d : ℕ) (ξ : Vec d) : 0 ≤ decay d ξ ∧ decay d ξ ≤ 1 := by
  unfold decay
  exact ⟨inv_nonneg.mpr (pow_nonneg (base_pos d ξ).le _),
    inv_le_one_of_one_le₀ (one_le_pow₀ (base_one d ξ))⟩

theorem decay_integrable (d : ℕ) : Integrable (decay d) volume := by
  have H := integrable_one_add_norm (μ:=(volume : Measure (Vec d)))
    (r:=((d+1:ℕ):ℝ))
    (by simp : (Module.finrank ℝ (Vec d):ℝ)<((d+1:ℕ):ℝ))
  apply (H.const_mul ((2:ℝ)^(d+1))).mono' (decay_continuous d).aestronglyMeasurable
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (decay_bounds d ξ).1]
  have hB := base_pos d ξ
  have hX : 0<1+‖ξ‖ := by positivity
  have h := pow_le_pow_left₀ hX.le (norm_le_two_base d ξ) (d+1)
  rw [mul_pow] at h
  have h' := mul_le_mul_of_nonneg_left h
    (show 0≤(base d ξ^(d+1))⁻¹ by positivity)
  have he : (base d ξ^(d+1))⁻¹*((2:ℝ)^(d+1)*base d ξ^(d+1)) =
      (2:ℝ)^(d+1) := by
    field_simp [pow_ne_zero (d+1) hB.ne'] <;> ring
  rw [he] at h'
  rw [Real.rpow_neg hX.le,Real.rpow_natCast]
  change decay d ξ ≤ (2:ℝ)^(d+1)*((1+‖ξ‖)^(d+1))⁻¹
  -- Express the same inequality as division by the positive weight.
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (pow_pos hX _)).mpr h'

theorem decay_mem_two (d : ℕ) : MemLp (decay d) 2 volume := by
  have hi := decay_integrable d
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  apply hi.mono' (hi.aestronglyMeasurable.pow 2)
  filter_upwards with ξ
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith only [mul_nonneg (decay_bounds d ξ).1 (sub_nonneg.mpr (decay_bounds d ξ).2)]

/-- none = value; some i = actual angular derivative in coordinate i. -/
def angular (d : ℕ) (j : Option (Fin d)) (ξ : Vec d) : ℂ :=
  match j with
  | none => 1
  | some i => (↑(2*Real.pi*ξ i) : ℂ)*Complex.I

theorem angular_continuous (d : ℕ) (j : Option (Fin d)) : Continuous (angular d j) := by
  cases j with
  | none => exact continuous_const
  | some i =>
      exact (Complex.continuous_ofReal.comp
        (continuous_const.mul (PiLp.continuous_apply 2 _ i))).mul continuous_const

theorem angular_le_base (d : ℕ) (j : Option (Fin d)) (ξ : Vec d) :
    ‖angular d j ξ‖ ≤ base d ξ := by
  cases j with
  | none => simpa [angular] using base_one d ξ
  | some i =>
      change ‖(↑(2*Real.pi*ξ i) : ℂ)*Complex.I‖ ≤ base d ξ
      rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
        abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
      exact (mul_le_mul_of_nonneg_left (by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ξ i)
        (by positivity : 0≤2*Real.pi)).trans (radial_le_base d ξ)

/-- The literal multiplier on the native normalized order-2(d+2)
spectral coordinate. -/
def symbol (d : ℕ) (j : Option (Fin d)) (ξ : Vec d) : ℂ :=
  angular d j ξ / (↑(weight d (d+2) ξ) : ℂ)

theorem weight_pos (d : ℕ) (ξ : Vec d) : 0<weight d (d+2) ξ :=
  pow_pos (base_pos d ξ) _

theorem symbol_continuous (d : ℕ) (j : Option (Fin d)) : Continuous (symbol d j) := by
  unfold symbol
  apply (angular_continuous d j).div
    (Complex.continuous_ofReal.comp ((base_continuous d).pow (d+2)))
  intro ξ
  exact_mod_cast (weight_pos d ξ).ne'

theorem symbol_decay (d : ℕ) (j : Option (Fin d)) (ξ : Vec d) :
    ‖symbol d j ξ‖ ≤ decay d ξ := by
  unfold symbol
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos d ξ)]
  calc
    _ ≤ base d ξ/weight d (d+2) ξ :=
      div_le_div_of_nonneg_right (angular_le_base d j ξ) (weight_pos d ξ).le
    _ = _ := by
      change base d ξ/(base d ξ^(d+2))=(base d ξ^(d+1))⁻¹
      rw [show d+2=(d+1)+1 by omega,pow_succ]
      field_simp [(base_pos d ξ).ne',pow_ne_zero (d+1) (base_pos d ξ).ne'] <;> ring

theorem symbol_mem_two (d : ℕ) (j : Option (Fin d)) :
    MemLp (symbol d j) 2 volume :=
  (decay_mem_two d).mono' (symbol_continuous d j).aestronglyMeasurable
    (.of_forall fun ξ => symbol_decay d j ξ)

theorem symbol_mem_top (d : ℕ) (j : Option (Fin d)) :
    MemLp (symbol d j) ∞ volume :=
  memLp_top_of_bound (symbol_continuous d j).aestronglyMeasurable 1
    (.of_forall fun ξ => (symbol_decay d j ξ).trans (decay_bounds d ξ).2)

def symbolTwo (d : ℕ) (j : Option (Fin d)) :
    Lp ℂ 2 (volume : Measure (Vec d)) :=
  (symbol_mem_two d j).toLp (symbol d j)

def symbolTop (d : ℕ) (j : Option (Fin d)) :
    Lp ℂ ∞ (volume : Measure (Vec d)) :=
  (symbol_mem_top d j).toLp (symbol d j)

/-- L² frequency readout of the zeroth or first spatial jet. -/
def jetTwo (d : ℕ) (j : Option (Fin d)) : Spectrum d →L[ℝ] Spectrum d :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E:=CVec d)).holderL volume ∞ 2 2 (symbolTop d j)

/-- L¹ frequency readout of the same jet. -/
def jetOne (d : ℕ) (j : Option (Fin d)) : Spectrum d →L[ℝ] FreqL1 d :=
  (ContinuousLinearMap.lsmul ℝ ℂ (E:=CVec d)).holderL volume 2 2 1 (symbolTwo d j)

theorem jetTwo_ae (d : ℕ) (j : Option (Fin d)) (q : Spectrum d) :
    (fun ξ => jetTwo d j q ξ) =ᵐ[volume] fun ξ => symbol d j ξ • q ξ := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℂ (E:=CVec d)).coeFn_holder
    (r:=2) (symbolTop d j) q,(symbol_mem_top d j).coeFn_toLp] with ξ h hs
  change jetTwo d j q ξ = _
  rw [jetTwo,ContinuousLinearMap.holderL_apply_apply] 
  rw [h,show symbolTop d j ξ=symbol d j ξ from hs]
  rfl

theorem jetOne_ae (d : ℕ) (j : Option (Fin d)) (q : Spectrum d) :
    (fun ξ => jetOne d j q ξ) =ᵐ[volume] fun ξ => symbol d j ξ • q ξ := by
  filter_upwards [(ContinuousLinearMap.lsmul ℝ ℂ (E:=CVec d)).coeFn_holder
    (r:=1) (symbolTwo d j) q,(symbol_mem_two d j).coeFn_toLp] with ξ h hs
  change jetOne d j q ξ = _
  rw [jetOne,ContinuousLinearMap.holderL_apply_apply]
  rw [h,show symbolTwo d j ξ=symbol d j ξ from hs]
  rfl

/-- Physical Plancherel jet; the underlying map is continuous linear
in the very same normalized spectrum. -/
def physicalTwo (d : ℕ) (j : Option (Fin d)) : Spectrum d →L[ℝ] Spectrum d :=
  ((Lp.fourierTransformₗᵢ (Vec d) (CVec d)).symm.toContinuousLinearMap.restrictScalars ℝ).comp
    (jetTwo d j)

/-- Point evaluation of the physical inverse Fourier synthesis. -/
def physicalPoint (d : ℕ) (j : Option (Fin d)) (x : Vec d) :
    Spectrum d →L[ℝ] CVec d :=
  (CriticalSynthesisTime.synthesis (volume : Measure (Vec d)) id measurable_id x).comp
    (jetOne d j)

theorem physicalPoint_eq (d : ℕ) (j : Option (Fin d)) (q : Spectrum d) (x : Vec d) :
    physicalPoint d j x q = fouriermanSynthesis volume id
      (fun ξ => symbol d j ξ • q ξ) x := by
  unfold physicalPoint
  rw [ContinuousLinearMap.comp_apply,CriticalSynthesisTime.synthesis_apply]
  unfold fouriermanSynthesis
  apply integral_congr_ae
  filter_upwards [jetOne_ae d j q] with ξ h
  rw [h]

theorem physicalPoint_bound (d : ℕ) (j : Option (Fin d)) (q : Spectrum d) (x : Vec d) :
    ‖physicalPoint d j x q‖ ≤ ‖jetOne d j‖*‖q‖ := by
  have H : ‖CriticalSynthesisTime.synthesis (volume : Measure (Vec d)) id measurable_id x
      (jetOne d j q)‖ ≤ ‖jetOne d j q‖ := by
    rw [CriticalSynthesisTime.synthesis_apply,L1.norm_eq_integral_norm]
    unfold fouriermanSynthesis
    exact (norm_integral_le_integral_norm _).trans (le_of_eq (by simp only [Circle.norm_smul]))
  exact H.trans ((jetOne d j).le_opNorm q)

/-- One constant controls the actual L² readout and all point
evaluations of the first-order Fourier jets. -/
theorem common_bound (d : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (j : Option (Fin d)) (q : Spectrum d),
      ‖physicalTwo d j q‖≤C*‖q‖ ∧
      ∀ x : Vec d, ‖physicalPoint d j x q‖≤C*‖q‖ := by
  let C : ℝ := 1+∑ j : Option (Fin d), (‖physicalTwo d j‖+‖jetOne d j‖)
  have hsum : 0≤∑ j : Option (Fin d),(‖physicalTwo d j‖+‖jetOne d j‖) :=
    Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro j q
  have H := Finset.single_le_sum (f:=fun k : Option (Fin d) =>
    ‖physicalTwo d k‖+‖jetOne d k‖)
    (fun k _ => by positivity) (Finset.mem_univ j)
  have h2 : ‖physicalTwo d j‖≤C := by
    dsimp [C]; linarith only [H,norm_nonneg (jetOne d j)]
  have h1 : ‖jetOne d j‖≤C := by
    dsimp [C]; linarith only [H,norm_nonneg (physicalTwo d j)]
  exact ⟨((physicalTwo d j).le_opNorm q).trans
    (mul_le_mul_of_nonneg_right h2 (norm_nonneg q)),fun x =>
    (physicalPoint_bound d j q x).trans (mul_le_mul_of_nonneg_right h1 (norm_nonneg q))⟩

#check @symbol_mem_two
#check @symbol_mem_top
#check @common_bound
end
end AttackOnStokes.Bridges.O3BesselJetMultipliers
