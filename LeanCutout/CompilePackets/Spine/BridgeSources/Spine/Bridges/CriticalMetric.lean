import Spine.Bridges.GraphEnergyBalance
import Spine.Bridges.CriticalBarrier
import Spine.Bridges.SpectralInterpolation
import Spine.Bridges.FluxNorm
namespace AttackOnStokes.Bridges.CriticalMetric
open MeasureTheory Set FourierTrace StokesSpectrum
open scoped ENNReal InnerProductSpace Interval
noncomputable section
variable {d : ℕ} {α : Type*} [MeasurableSpace α] (M : Model d α)

/-- A physical Fourier radius bounded by the inhomogeneous chart radius.
The constant one reads ordinary kinetic energy. The square root of the
Laplacian symbol reads homogeneous Sobolev energies. -/
structure Radius where
  ρ : α → ℝ
  meas : Measurable ρ
  even : ∀ ξ, ρ (M.reflect ξ)=ρ ξ
  nonneg : ∀ ξ, 0 ≤ ρ ξ
  bound : ∀ ξ, ρ ξ ≤ Real.sqrt (M.m ξ)

def kinetic : Radius M := ⟨fun _ => 1,measurable_const,fun _ => rfl,fun _ => zero_le_one,
  fun ξ => (Real.le_sqrt (by norm_num) (by linarith [M.one_le ξ])).mpr (by simpa using M.one_le ξ)⟩

private theorem wave_le (b : Bool) (ξ : α) : wave M b ξ ≤ M.m ξ := by
  change M.m ξ - (if b then 1 else 0) ≤ _; cases b <;> simp

def physical (b : Bool) : Radius M where
  ρ ξ := Real.sqrt (wave M b ξ)
  meas := (M.meas.sub measurable_const).sqrt
  even ξ := by simp [wave,M.even]
  nonneg _ := Real.sqrt_nonneg _
  bound ξ := Real.sqrt_le_sqrt (wave_le M b ξ)

variable {M} (W : Radius M)
private theorem den (q : ℕ) (ξ : α) : (Real.sqrt (M.m ξ))^q = M.m ξ ^ ((q:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast (zero_le_one.trans (M.one_le ξ))]; congr 1; ring

def symbol (q : ℕ) : Symbol M where
  g ξ := Real.sqrt ((W.ρ ξ)^q / M.m ξ ^ ((q:ℝ)/2))
  mem := memLp_top_of_bound (((W.meas.pow_const q).div (M.meas.pow_const _)).sqrt).aestronglyMeasurable 1 (.of_forall fun ξ => by
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_one]
    rw [div_le_one (Real.rpow_pos_of_pos (zero_lt_one.trans_le (M.one_le ξ)) _),← den]
    exact pow_le_pow_left₀ (W.nonneg _) (W.bound _) _)
  even ξ := by rw [W.even,M.even]

abbrev Q (q : ℕ) := multiplier M (symbol W q)

theorem symbol_sq (q : ℕ) (ξ : α) :
    ((symbol W q).g ξ)^2 * M.m ξ ^ ((q:ℝ)/2) = (W.ρ ξ)^q := by
  change (Real.sqrt (_ / _))^2 * _ = _
  rw [Real.sq_sqrt (div_nonneg (pow_nonneg (W.nonneg _) _) (Real.rpow_nonneg (zero_le_one.trans (M.one_le ξ)) _)),
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le (M.one_le ξ)) _).ne']

theorem commute (q : ℕ) (u : H M) : J M (Q W q u)=Q W q (J M u) := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [multiplier_ae M (lower M) (Q W q u),multiplier_ae M (symbol W q) u,
    multiplier_ae M (symbol W q) (J M u),multiplier_ae M (lower M) u] with ξ h1 h2 h3 h4
  rw [h1,h2,h3,h4,smul_comm]

/-- Passing between a physical duality integral and the Hilbert graph inner
product is valid at arbitrary adjacent real orders, including negative ones. -/
theorem duality (q : ℕ) (f u : H M) :
    ⟪Q W q f,Q W q u⟫_ℝ = ∫ ξ, W.ρ ξ^q * ⟪coefficients M ((q:ℝ)/2-1) f ξ,coefficients M ((q:ℝ)/2+1) u ξ⟫_ℝ ∂M.μ := by
  change ⟪(Q W q f).1,(Q W q u).1⟫_ℝ = _
  rw [L2.inner_def]; apply integral_congr_ae
  filter_upwards [multiplier_ae M (symbol W q) f,multiplier_ae M (symbol W q) u] with ξ hf hu
  rw [hf,hu,← FluxNorm.weighted_raw M ((q:ℝ)/2-1) f ξ,← FluxNorm.weighted_raw M ((q:ℝ)/2+1) u ξ]
  dsimp only [FluxNorm.weighted]; simp only [real_inner_smul_left,real_inner_smul_right]
  have hp := zero_lt_one.trans_le (M.one_le ξ)
  have he : M.m ξ ^ (((q:ℝ)/2-1)/2) * M.m ξ ^ (((q:ℝ)/2+1)/2) = M.m ξ ^ ((q:ℝ)/2) := by rw [← Real.rpow_add hp]; congr 1; ring
  rw [← symbol_sq W q ξ,← he]; ring

/-- Conversion from the spatial norm of the native critical trace to its
physical homogeneous or ordinary coefficient energy. -/
theorem energy (q : ℕ) (u : H M) :
    SobolevProduct.energy M.μ W.ρ q (fun ξ => ‖coefficients M ((q:ℝ)/2) u ξ‖ₑ) = ‖Q W q u‖ₑ^2 := by
  change _ = ‖(Q W q u).1‖ₑ^2
  rw [Lp.enorm_def,FluxNorm.square]; apply lintegral_congr_ae
  filter_upwards [multiplier_ae M (symbol W q) u] with ξ h
  change (SobolevProduct.factor q (W.ρ ξ) * ‖coefficients M ((q:ℝ)/2) u ξ‖ₑ)^2 = ‖(Q W q u).1 ξ‖ₑ^2
  rw [h,← FluxNorm.weighted_raw M ((q:ℝ)/2) u ξ]
  simp only [FluxNorm.weighted,enorm_smul,mul_pow,← mul_assoc]
  congr 1
  have hp := zero_lt_one.trans_le (M.one_le ξ)
  rw [SobolevProduct.factor,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (pow_nonneg (W.nonneg _) _),
    Real.enorm_eq_ofReal (show 0≤(symbol W q).g ξ from Real.sqrt_nonneg _),
    Real.enorm_eq_ofReal (Real.rpow_nonneg hp.le _),← ENNReal.ofReal_pow (show 0≤(symbol W q).g ξ from Real.sqrt_nonneg _),
    ← ENNReal.ofReal_pow (Real.rpow_nonneg hp.le _),← ENNReal.ofReal_mul (sq_nonneg _),
    ← Real.rpow_mul_natCast hp.le,show (((q:ℝ)/2)/2)*(2:ℕ)=(q:ℝ)/2 by norm_num,symbol_sq]

/-- The nonnegative physical square-root viscous symbol, including the zero
frequency of the Euclidean continuum. -/
def gradient (M : Model d α) (b : Bool) : Symbol M where
  g ξ := Real.sqrt ((viscous M b).g ξ)
  mem := memLp_top_of_bound ((M.meas.sub measurable_const).div M.meas).sqrt.aestronglyMeasurable 1 (.of_forall fun ξ => by
    change ‖Real.sqrt (wave M b ξ / M.m ξ)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_one,div_le_one (zero_lt_one.trans_le (M.one_le ξ))]
    exact wave_le M b ξ)
  even ξ := by rw [(viscous M b).even]

abbrev G (M : Model d α) (b : Bool) := multiplier M (gradient M b)

theorem dissipation (q : ℕ) (b : Bool) (u : H M) :
    ⟪Q W q (D M b u),Q W q u⟫_ℝ=‖G M b (Q W q u)‖^2 := by
  rw [← real_inner_self_eq_norm_sq]
  change ⟪(Q W q (D M b u)).1,(Q W q u).1⟫_ℝ=⟪(G M b (Q W q u)).1,(G M b (Q W q u)).1⟫_ℝ
  rw [L2.inner_def,L2.inner_def]; apply integral_congr_ae
  filter_upwards [multiplier_ae M (symbol W q) (D M b u),multiplier_ae M (viscous M b) u,
    multiplier_ae M (symbol W q) u,multiplier_ae M (gradient M b) (Q W q u)] with ξ h1 h2 h3 h4
  rw [h1,h2,h4,h3]
  simp only [real_inner_smul_left,real_inner_smul_right]
  have sq : (gradient M b).g ξ ^ 2 = (viscous M b).g ξ := Real.sq_sqrt
    (div_nonneg (wave_nonneg M b _) (zero_le_one.trans (M.one_le _)))
  rw [← sq]; ring

def nativeRadius (M : Model d α) : Radius M := ⟨fun ξ => Real.sqrt (M.m ξ),M.meas.sqrt,
  fun ξ => by rw [M.even],fun _ => Real.sqrt_nonneg _,fun _ => le_rfl⟩

/-- Every lower Fourier energy is finite on a native high-order graph slice. -/
theorem energy_le (q : ℕ) (r : ℝ) (hq : (q:ℝ)/2 ≤ r) (u : H M) :
    SobolevProduct.energy M.μ W.ρ q (fun ξ => ‖coefficients M r u ξ‖ₑ) ≤ ‖u‖ₑ^2 := by
  change _ ≤ ‖u.1‖ₑ^2
  rw [Lp.enorm_def,FluxNorm.square]; apply lintegral_mono; intro ξ
  have hp := zero_lt_one.trans_le (M.one_le ξ)
  have w : Real.sqrt ((W.ρ ξ)^q) ≤ M.m ξ ^ ((q:ℝ)/4) := by
    apply (Real.sqrt_le_sqrt (pow_le_pow_left₀ (W.nonneg ξ) (W.bound ξ) q)).trans_eq
    rw [den,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]; congr 1; ring
  have sc : Real.sqrt ((W.ρ ξ)^q)*M.m ξ^(-r/2) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right w (Real.rpow_nonneg hp.le _)).trans
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_one_of_one_le_of_nonpos (M.one_le ξ) (by linarith)
  change (SobolevProduct.factor q (W.ρ ξ)*‖coefficients M r u ξ‖ₑ)^2≤‖u.1 ξ‖ₑ^2
  rw [coefficients,enorm_smul,← mul_assoc,SobolevProduct.factor,Real.enorm_eq_ofReal (Real.rpow_nonneg hp.le _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  apply pow_le_pow_left'
  calc _ ≤ 1*‖u.1 ξ‖ₑ := mul_le_mul_left ((ENNReal.ofReal_le_ofReal sc).trans_eq ENNReal.ofReal_one) _
       _ = _ := one_mul _

theorem raw_low (q : ℕ) (u : H M) :
    SobolevProduct.energy M.μ W.ρ q (fun ξ => ‖coefficients M ((q:ℝ)/2+1) u ξ‖ₑ) = ‖Q W q (J M u)‖ₑ^2 := by
  rw [← energy]
  apply lintegral_congr_ae; filter_upwards [adjacent_coefficients M ((q:ℝ)/2) u] with ξ h
  rw [h]

theorem next_gradient (b : Bool) (q : ℕ) (u : H M) : Q (physical M b) (q+2) u = G M b (Q (physical M b) q u) := by
  let V := physical M b
  apply Subtype.ext; apply Lp.ext
  filter_upwards [multiplier_ae M (symbol V (q+2)) u,multiplier_ae M (gradient M b) (Q V q u),
    multiplier_ae M (symbol V q) u] with ξ hn hg hq
  rw [hn,hg,hq,smul_smul]; congr 1
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  have hp := zero_lt_one.trans_le (M.one_le ξ)
  have weight : M.m ξ ^ (((q+2:ℕ):ℝ)/2) = M.m ξ ^ ((q:ℝ)/2) * M.m ξ := by
    push_cast; rw [show ((q:ℝ)+2)/2 = (q:ℝ)/2+1 by ring,Real.rpow_add hp,Real.rpow_one]
  have hi := symbol_sq V (q+2) ξ
  have lo := symbol_sq V q ξ
  have ρsq : (V.ρ ξ)^2 = wave M b ξ := Real.sq_sqrt (wave_nonneg M b ξ)
  rw [weight,pow_add,ρsq] at hi
  change ((symbol V (q+2)).g ξ)^2 = ((gradient M b).g ξ*(symbol V q).g ξ)^2
  rw [mul_pow,show ((gradient M b).g ξ)^2=wave M b ξ/M.m ξ from Real.sq_sqrt (div_nonneg (wave_nonneg M b _) hp.le)]
  apply (mul_right_cancel₀ (mul_ne_zero (Real.rpow_pos_of_pos hp _).ne' hp.ne'))
  rw [hi,← lo]; field_simp

theorem raw_high (b : Bool) (q : ℕ) (u : H M) :
    SobolevProduct.energy M.μ (physical M b).ρ (q+2) (fun ξ => ‖coefficients M ((q:ℝ)/2+1) u ξ‖ₑ) =
      ‖G M b (Q (physical M b) q u)‖ₑ^2 := by
  rw [← next_gradient,← energy]
  congr 2; push_cast; ring_nf

#print axioms raw_high
#print axioms energy_le
#print axioms duality
#print axioms energy
#print axioms dissipation
end
end AttackOnStokes.Bridges.CriticalMetric