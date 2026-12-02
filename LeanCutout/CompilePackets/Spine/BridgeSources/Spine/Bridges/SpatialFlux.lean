import Spine.Bridges.FluxAlgebra
import Spine.Bridges.FluxChart
namespace AttackOnStokes.Bridges.SpatialFlux
open MeasureTheory Set FourierTrace FourierProjection FluxEnergy
open scoped ENNReal InnerProductSpace ComplexConjugate
noncomputable section

abbrev alpha (d : ℕ) := ((d:ℝ)+1)/2
abbrev target (d : ℕ) := (d:ℝ)/2-1

theorem wave_real {n : ℕ} (a : Fin n → ℝ) : conjugate n (wave a)=wave a := by
  ext i; simp [wave,map_ofNat]

theorem wave_neg {n : ℕ} (a : Fin n → ℝ) : wave (fun i => -(a i)) = -wave a := by
  ext i; simp [wave]

theorem wave_dot {n : ℕ} (a : Fin n → ℝ) (v : Velocity n) (h : ⟪wave a,v⟫_ℂ=0) :
    ∑ i, (a i:ℂ)*v i=0 := by
  have he : ⟪wave a,v⟫_ℂ = (↑(2*Real.pi):ℂ)*∑ i, (a i:ℂ)*v i := by
    simp [PiLp.inner_apply,RCLike.inner_apply,wave,Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc,map_ofNat]
  rw [he] at h; exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast (by positivity : 2*Real.pi≠0))

section Convolution
variable {Ω U : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  (μ : Measure Ω) [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {n : ℕ} (k : Ω → Velocity n)
  [AddCommGroup U] [Module ℝ U] (raw : U → Ω → Velocity n)

structure RawInput : Prop where
  mem : ∀ a, MemLp (raw a) 2 μ
  add : ∀ a b, raw (a+b) =ᵐ[μ] raw a+raw b
  smul : ∀ (c : ℝ) a, raw (c • a) =ᵐ[μ] c • raw a

def convolve (a b : U) := ProjectedTensor.integral μ k (raw a) (raw b)

variable {raw}
theorem conv_addL (h : RawInput μ raw) (a b c : U) (z : Ω) : convolve μ k raw (a+b) c z = convolve μ k raw a c z+convolve μ k raw b c z :=
  (FluxAlgebra.congr_ae μ k (h.add a b) Filter.EventuallyEq.rfl z).trans (FluxAlgebra.add_left μ k (h.mem a) (h.mem b) (h.mem c) z)

theorem conv_addR (h : RawInput μ raw) (a b c : U) (z : Ω) : convolve μ k raw a (b+c) z = convolve μ k raw a b z+convolve μ k raw a c z :=
  (FluxAlgebra.congr_ae μ k Filter.EventuallyEq.rfl (h.add b c) z).trans (FluxAlgebra.add_right μ k (h.mem a) (h.mem b) (h.mem c) z)

theorem conv_smulL (h : RawInput μ raw) (c : ℝ) (a b : U) (z : Ω) : convolve μ k raw (c • a) b z = c • convolve μ k raw a b z :=
  (FluxAlgebra.congr_ae μ k (h.smul c a) Filter.EventuallyEq.rfl z).trans (FluxAlgebra.smul_left μ c k _ _ z)

theorem conv_smulR (h : RawInput μ raw) (c : ℝ) (a b : U) (z : Ω) : convolve μ k raw a (c • b) z = c • convolve μ k raw a b z :=
  (FluxAlgebra.congr_ae μ k Filter.EventuallyEq.rfl (h.smul c b) z).trans (FluxAlgebra.smul_right μ c k _ _ z)

end Convolution

namespace Euclidean
variable (d : ℕ)
abbrev m := FourierTrace.euclidean (d+2)
abbrev raw := coefficients (m d) (alpha d)
abbrev k (z : FourierTrace.Euclidean (d+2)) := wave z
abbrev output := convolve volume (k d) (raw d)

theorem input : RawInput volume (raw d) := ⟨FluxNorm.raw_mem (m d) (by unfold alpha; positivity),FluxNorm.raw_add (m d) _,FluxNorm.raw_smul (m d) _⟩

private def kernel : FluxChart.Kernel (m d) (target d) where
  q := output d
  meas a b := FluxAlgebra.measurable volume (by
    change Measurable (fun ξ : FourierTrace.Euclidean (d+2) => WithLp.toLp 2 (fun i => ((2*Real.pi*ξ i:ℝ):ℂ)))
    apply (PiLp.continuous_toLp 2 _).measurable.comp; apply measurable_pi_lambda; intro i
    exact Complex.continuous_ofReal.measurable.comp (measurable_const.mul (PiLp.continuous_apply 2 _ i).measurable))
    (FluxNorm.raw_measurable _ _ _) (FluxNorm.raw_measurable _ _ _)
  admiss a b := .of_forall fun z => by
    have hr := FluxAlgebra.reality volume (k d) (raw d a) (raw d b) (fun x => wave_real x) (fun x => wave_neg x)
      (FluxNorm.raw_reality _ _ _) (FluxNorm.raw_reality _ _ _) z
    constructor
    · intro i; exact congrArg (fun v : Velocity (d+2) => v i) hr
    · exact wave_dot z _ (FluxAlgebra.integral_transverse volume ((input d).mem a) ((input d).mem b) z)
  C := (FluxEnergy.euclidean d).choose
  finite := (FluxEnergy.euclidean d).choose_spec.1
  bound a b := by
    have hp (z : FourierTrace.Euclidean (d+2)) : 0 < SobolevProduct.bessel z := by unfold SobolevProduct.bessel; positivity
    have hm (z : FourierTrace.Euclidean (d+2)) : (m d).m z = (SobolevProduct.bessel z)^2 := by
      unfold SobolevProduct.bessel; rw [Real.sq_sqrt (by positivity)]; rfl
    rw [FluxNorm.energy_output _ _ hp hm]
    change forceEnergy volume SobolevProduct.bessel d (ProjectedTensor.integral volume (fun z : FourierTrace.Euclidean (d+2) => wave z) (raw d a) (raw d b)) ≤ _
    have hi := (FluxEnergy.euclidean d).choose_spec.2 (raw d a) (raw d b) (FluxNorm.raw_measurable _ _ _) (FluxNorm.raw_measurable _ _ _)
    have E (u : FluxChart.H (m d)) := FluxNorm.energy_input _ _ hp hm (d+1) u
    exact hi.trans_eq (by rw [show SobolevProduct.energy volume SobolevProduct.bessel (d+1) (fun x => ‖raw d a x‖ₑ)=‖a‖ₑ^2 from by simpa [raw,alpha,m,FourierTrace.euclidean] using E a,
      show SobolevProduct.energy volume SobolevProduct.bessel (d+1) (fun x => ‖raw d b x‖ₑ)=‖b‖ₑ^2 from by simpa [raw,alpha,m,FourierTrace.euclidean] using E b])
  addL a b c := .of_forall (conv_addL volume _ (input d) a b c)
  addR a b c := .of_forall (conv_addR volume _ (input d) a b c)
  smulL c a b := .of_forall (conv_smulL volume _ (input d) c a b)
  smulR c a b := .of_forall (conv_smulR volume _ (input d) c a b)

def B := FluxChart.bilinear (kernel d)

theorem norm_B (a b : FluxChart.H (m d)) :
    ‖B d a b‖ ≤ Real.sqrt (FluxEnergy.euclidean d).choose.toReal*‖a‖*‖b‖ := FluxChart.norm_le _ _ _

theorem coefficients_B (a b : FluxChart.H (m d)) :
    coefficients (m d) (target d) (B d a b) =ᵐ[volume] output d a b := FluxChart.bilinear_raw _ _ _

#print axioms coefficients_B
end Euclidean
end
end AttackOnStokes.Bridges.SpatialFlux