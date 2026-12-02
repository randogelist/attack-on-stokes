import Spine.Bridges.ProjectedTensor
namespace AttackOnStokes.Bridges.FluxEnergy
open MeasureTheory Set FourierTrace SobolevProduct ProjectedTensor
open scoped ENNReal InnerProductSpace
noncomputable section

variable {Ω : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω] {d : ℕ}

def forceEnergy (μ : Measure Ω) (ρ : Ω → ℝ) (s : ℕ) (f : Ω → Velocity d) :=
  ∫⁻ z, (factor s (ρ z) * ENNReal.ofReal ((ρ z)⁻¹) * ‖f z‖ₑ)^2 ∂μ

/-- The order s−1 norm of the actual projected signed divergence is
controlled by the order s norm of the nonnegative tensor majorant. -/
theorem derivative (μ : Measure Ω) (ρ : Ω → ℝ) (n : ℕ) (k u v : Ω → Velocity d)
    (hρ : ∀ z, 0 < ρ z) (hk : ∀ z, ‖k z‖ ≤ ρ z) :
    forceEnergy μ ρ n (ProjectedTensor.integral μ k u v) ≤
      energy μ ρ n (envelope μ (fun x => ‖u x‖ₑ) (fun x => ‖v x‖ₑ)) := by
  apply lintegral_mono; intro z
  apply pow_le_pow_left'
  let B := envelope μ (fun x => ‖u x‖ₑ) (fun x => ‖v x‖ₑ) z
  have K : ‖k z‖ₑ ≤ ENNReal.ofReal (ρ z) := by simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hk z)
  have f := (enorm_integral μ k u v z).trans (mul_le_mul_left K B)
  have H := mul_le_mul_right f (factor n (ρ z)*ENNReal.ofReal ((ρ z)⁻¹))
  apply H.trans_eq
  have cancel : ENNReal.ofReal ((ρ z)⁻¹) * ENNReal.ofReal (ρ z) = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hρ z).le),inv_mul_cancel₀ (hρ z).ne',ENNReal.ofReal_one]
  change factor n (ρ z)*ENNReal.ofReal ((ρ z)⁻¹)*(ENNReal.ofReal (ρ z)*B) = factor n (ρ z)*B
  rw [mul_assoc,← mul_assoc (ENNReal.ofReal ((ρ z)⁻¹)),cancel,one_mul]

/-- Wave vector in the 2π convention of the native Stokes eigenvalue. -/
def wave {n : ℕ} (a : Fin n → ℝ) : Velocity n := WithLp.toLp 2 (fun i => ((2*Real.pi*a i : ℝ):ℂ))

theorem square_wave {n : ℕ} (x : Fin n → ℝ) : ‖wave x‖^2 = 4*Real.pi^2*∑ i, (x i)^2 := by
  rw [EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  change ‖((2*Real.pi*x i:ℝ):ℂ)‖^2 = _
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]; ring

theorem euclidean (d : ℕ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u v : Euclidean (d+2) → Velocity (d+2), Measurable u → Measurable v →
      forceEnergy volume bessel d (ProjectedTensor.integral volume (fun z => wave z) u v) ≤
        C * energy volume bessel (d+1) (fun x => ‖u x‖ₑ) * energy volume bessel (d+1) (fun x => ‖v x‖ₑ) := by
  obtain ⟨C,hC,h⟩ := SobolevProduct.euclidean d
  refine ⟨C,hC,fun u v hu hv => (derivative _ _ _ _ _ _ ?_ ?_).trans (h _ _ hu.enorm hv.enorm)⟩
  · intro z; unfold bessel; positivity
  · intro z; apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
    rw [square_wave,← EuclideanSpace.real_norm_sq_eq]; linarith

theorem periodic (d : ℕ) (homogeneous : Bool) :
    let ρ := latticeRadius (n:=d+2) homogeneous
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ u v : (Fin (d+2) → ℤ) → Velocity (d+2),
      forceEnergy Measure.count ρ d (ProjectedTensor.integral Measure.count (fun z => wave (fun i => (z i : ℝ))) u v) ≤
        C * energy Measure.count ρ (d+1) (fun x => ‖u x‖ₑ) * energy Measure.count ρ (d+1) (fun x => ‖v x‖ₑ) := by
  let ρ := latticeRadius (n:=d+2) homogeneous
  obtain ⟨C,hC,h⟩ := SobolevProduct.periodic d homogeneous
  refine ⟨C,hC,fun u v => (derivative _ _ _ _ _ _ ?_ ?_).trans (h _ _ (measurable_of_countable _) (measurable_of_countable _))⟩
  · intro z; unfold latticeRadius; split
    · rename_i hz
      have hh := (FourierTrace.periodic (d+2) true).one_le (⟨z,hz.2⟩ : FourierTrace.Lattice (d+2))
      change 1 ≤ (if true then 0 else 1) + 4*Real.pi^2*∑ i, (z i : ℝ)^2 at hh
      simp only [if_true,zero_add] at hh
      exact Real.sqrt_pos.mpr (zero_lt_one.trans_le hh)
    · positivity
  · intro z; unfold latticeRadius; split
    · apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr; rw [square_wave]
    · apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr; rw [square_wave]; linarith

#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.FluxEnergy
