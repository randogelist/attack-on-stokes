import Spine.Bridges.SpatialFlux
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
namespace AttackOnStokes.Bridges.SpatialFlux.Periodic
open MeasureTheory Set FourierTrace FourierProjection FluxEnergy
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section

variable {β : Type*} [MeasurableSpace β] [MeasurableSingletonClass β] [Zero β]

/-- Omit the zero atom of a counting measure when the integrand vanishes there. -/
theorem omit_zero (g : β → ℝ≥0∞) (hg : g 0=0) :
    ∫⁻ x, g x ∂Measure.count = ∫⁻ x : {x : β // x ≠ 0}, g x.1 ∂Measure.count := by
  classical
  rw [lintegral_count,lintegral_count]
  have h := tsum_subtype ({x : β | x ≠ 0}) g
  apply Eq.trans _ h.symm
  congr 1; funext x; by_cases h : x=0
  · subst x; simp [hg]
  · simp [h]

variable (d : ℕ) (hom : Bool)
abbrev G := Fin (d+2) → ℤ
abbrev m := FourierTrace.periodic (d+2) hom
abbrev subraw := coefficients (m d hom) (alpha d)
def raw (u : FluxChart.H (m d hom)) (x : G d) : Velocity (d+2) :=
  if h : x=0 then 0 else subraw d hom u ⟨x,h⟩
abbrev k (z : G d) := wave (fun i => (z i : ℝ))
abbrev allOutput := convolve (Measure.count : Measure (G d)) (k d) (raw d hom)
abbrev output (a b : FluxChart.H (m d hom)) (z : FourierTrace.Lattice (d+2)) := allOutput d hom a b z.1

theorem raw_sub (u : FluxChart.H (m d hom)) (x : FourierTrace.Lattice (d+2)) : raw d hom u x.1=subraw d hom u x := by simp [raw,x.2]
theorem raw_zero (u : FluxChart.H (m d hom)) : raw d hom u 0=0 := by simp [raw]

theorem input : RawInput Measure.count (raw d hom) where
  mem a := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable,?_⟩
    have h := FluxNorm.raw_mem (m d hom) (r:=alpha d) (by unfold alpha; positivity) a
    have E : eLpNorm (raw d hom a) 2 Measure.count^2=eLpNorm (subraw d hom a) 2 (m d hom).μ^2 := by
      rw [FluxNorm.square,FluxNorm.square,omit_zero _ (by simp [raw_zero])]; apply lintegral_congr; intro x; rw [raw_sub]
    by_contra! hi
    rw [top_unique hi] at E
    have H := h.2.ne
    have hfin : eLpNorm (subraw d hom a) 2 (m d hom).μ^2 ≠ ⊤ := by finiteness
    exact hfin (by simpa using E.symm)
  add a b := Measure.ae_count_iff.mpr fun x => by
    by_cases h : x=0
    · subst x; simp [raw]
    · have eq := Measure.ae_count_iff.mp (FluxNorm.raw_add (m d hom) (alpha d) a b) ⟨x,h⟩
      simpa only [raw,dif_neg h,Pi.add_apply,subraw] using eq
  smul c a := Measure.ae_count_iff.mpr fun x => by
    by_cases h : x=0
    · subst x; simp [raw]
    · have eq := Measure.ae_count_iff.mp (FluxNorm.raw_smul (m d hom) (alpha d) c a) ⟨x,h⟩
      simpa only [raw,dif_neg h,Pi.smul_apply,subraw] using eq

private theorem raw_real (a : FluxChart.H (m d hom)) : ∀ᵐ x ∂Measure.count, raw d hom a (-x)=conjugate (d+2) (raw d hom a x) := by
  apply Measure.ae_count_iff.mpr; intro x; by_cases h : x=0
  · subst x; simp [raw]
  · have hh := Measure.ae_count_iff.mp (FluxNorm.raw_reality (m d hom) (alpha d) a) ⟨x,h⟩
    change subraw d hom a ⟨-x,neg_ne_zero.mpr h⟩ = conjugate (d+2) (subraw d hom a ⟨x,h⟩) at hh
    simpa only [raw,dif_neg h,dif_neg (neg_ne_zero.mpr h)] using hh

abbrev rho := SobolevProduct.latticeRadius (n:=d+2) hom
private theorem pos (z : FourierTrace.Lattice (d+2)) : 0 < rho d hom z.1 := by
  have hh := (m d true).one_le z
  change 1 ≤ (if true then 0 else 1)+latticeEigen z at hh
  simp only [if_true,zero_add] at hh
  cases hom
  · simp only [rho,SobolevProduct.latticeRadius,Bool.false_eq_true,false_and,if_false]; positivity
  · simp only [rho,SobolevProduct.latticeRadius,true_and,if_pos z.2]
    exact Real.sqrt_pos.mpr (zero_lt_one.trans_le hh)

private theorem weight (z : FourierTrace.Lattice (d+2)) : (m d hom).m z=(rho d hom z.1)^2 := by
  cases hom <;> simp [rho,SobolevProduct.latticeRadius,z.2,m,FourierTrace.periodic,latticeEigen,
    Real.sq_sqrt (by positivity : 0 ≤ 4*Real.pi^2*∑ i, (z.1 i : ℝ)^2),Real.sq_sqrt (by positivity : 0 ≤ 1+4*Real.pi^2*∑ i, (z.1 i : ℝ)^2)]

theorem full_input_energy (a : FluxChart.H (m d hom)) :
    SobolevProduct.energy Measure.count (rho d hom) (d+1) (fun x => ‖raw d hom a x‖ₑ)=‖a‖ₑ^2 := by
  have h := FluxNorm.energy_input _ _ (pos d hom) (weight d hom) (d+1) a
  change (∫⁻ x, (SobolevProduct.factor (d+1) (rho d hom x) * ‖raw d hom a x‖ₑ)^2 ∂Measure.count) = _
  rw [omit_zero _ (by simp [raw_zero])]
  simpa only [SobolevProduct.energy,m,FourierTrace.periodic,raw_sub,subraw,alpha,Nat.cast_add,Nat.cast_one] using h

private theorem energy_le (a b : FluxChart.H (m d hom)) :
    eLpNorm (FluxNorm.weighted (m d hom) (target d) (output d hom a b)) 2 (m d hom).μ^2 ≤
    (FluxEnergy.periodic d hom).choose * ‖a‖ₑ^2 * ‖b‖ₑ^2 := by
  rw [FluxNorm.energy_output _ _ (pos d hom) (weight d hom)]
  have he := (FluxEnergy.periodic d hom).choose_spec.2 (raw d hom a) (raw d hom b)
  rw [full_input_energy,full_input_energy] at he
  apply le_trans _ he
  change (∫⁻ z : FourierTrace.Lattice (d+2), _ ∂Measure.count) ≤ ∫⁻ z : G d, _ ∂Measure.count
  rw [lintegral_count,lintegral_count]
  exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.coe_injective _

private def kernel : FluxChart.Kernel (m d hom) (target d) where
  q := output d hom
  meas _ _ := measurable_of_countable _
  admiss a b := Measure.ae_count_iff.mpr fun z => by
    have hneg (z : G d) : k d (-z)= -(k d z) := by
      ext i; simp [k,wave]
    have hr := FluxAlgebra.reality Measure.count (k d) (raw d hom a) (raw d hom b) (fun _ => wave_real _) hneg
      (raw_real d hom a) (raw_real d hom b) z.1
    constructor
    · intro i; exact congrArg (fun v : Velocity (d+2) => v i) hr
    · exact wave_dot (fun i => ((z.1 i):ℝ)) _ (FluxAlgebra.integral_transverse Measure.count ((input d hom).mem a) ((input d hom).mem b) z.1)
  C := (FluxEnergy.periodic d hom).choose
  finite := (FluxEnergy.periodic d hom).choose_spec.1
  bound := energy_le d hom
  addL a b c := .of_forall fun z => conv_addL Measure.count _ (input d hom) a b c z.1
  addR a b c := .of_forall fun z => conv_addR Measure.count _ (input d hom) a b c z.1
  smulL c a b := .of_forall fun z => conv_smulL Measure.count _ (input d hom) c a b z.1
  smulR c a b := .of_forall fun z => conv_smulR Measure.count _ (input d hom) c a b z.1

def B := FluxChart.bilinear (kernel d hom)
theorem norm_B (a b : FluxChart.H (m d hom)) :
    ‖B d hom a b‖ ≤ Real.sqrt (FluxEnergy.periodic d hom).choose.toReal*‖a‖*‖b‖ := FluxChart.norm_le _ _ _

theorem coefficients_B (a b : FluxChart.H (m d hom)) :
    coefficients (m d hom) (target d) (B d hom a b) =ᵐ[Measure.count] output d hom a b := FluxChart.bilinear_raw _ _ _

#print axioms coefficients_B
end
end AttackOnStokes.Bridges.SpatialFlux.Periodic