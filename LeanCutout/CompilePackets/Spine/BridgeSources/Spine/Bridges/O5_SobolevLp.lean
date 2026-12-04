import Spine.Bridges.O5_DimensionalSobolev
import Spine.Bridges.O5_SpectralInterpolation
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! # O5 native Sobolev Lp norm and energy interpolation

Convert the previously assembled strong moment bound to the actual
extended Lp seminorm and MemLp on the original physical measure.
All conversions to Real occur at finite spectral energy. The
constant is independent of the velocity, and the zero-energy case
is included.

The periodic interpolation uses the actual scalar Parseval sum
and the original zero-mode condition. The two Serrin exponents
are obtained by specializing the integer spectral weight m.

Source candidate only; neither this file nor its O5 dependencies
have a matching native work-pass receipt.
-/

set_option autoImplicit false

namespace AttackOnStokes.Bridges.DimensionalGGHMMSM.O5

open MeasureTheory Set Filter
open scoped ENNReal Topology InnerProductSpace BigOperators
open D3_QFB.EnergyPath WeakQFDimensional

noncomputable section

def sobolevConstant (L p : ℝ) : ℝ :=
  (4*p*(2*L)^(p-2)/(p-2))^(1/p)

theorem sobolevConstant_pos {L p : ℝ} (hL : 0 < L) (hp : 2 < p) :
    0 < sobolevConstant L p := by
  unfold sobolevConstant
  apply Real.rpow_pos_of_pos
  exact div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (by positivity) _))
    (sub_pos.mpr hp)

private theorem sobolevConstant_power {L p : ℝ} (hL : 0 < L) (hp : 2 < p) :
    (sobolevConstant L p)^p = 4*p*(2*L)^(p-2)/(p-2) := by
  unfold sobolevConstant
  have hp0 : 0 < p := by linarith
  have hB : 0 ≤ 4*p*(2*L)^(p-2)/(p-2) := by positivity
  rw [← Real.rpow_mul hB,show 1/p*p = 1 by field_simp [hp0.ne'],Real.rpow_one]

/-- Factor the strong moment bound into the p-th power of the
homogeneous norm, including zero energy. -/
theorem sobolevMomentBound_factor {L p : ℝ} (hL : 0 < L) (hp : 2 < p)
    (E : ℝ≥0∞) (hE : E < ⊤) :
    sobolevMomentBound L p E =
      ENNReal.ofReal ((sobolevConstant L p * Real.sqrt E.toReal)^p) := by
  let A := Real.sqrt E.toReal
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hp0 : 0 < p := by linarith
  have hE' : ENNReal.ofReal (A^2) = E := by
    dsimp [A]
    rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hE.ne]
  calc
    sobolevMomentBound L p E =
        ENNReal.ofReal ((4*p*((2*L*A)^(p-2)*A^2))/(p-2)) := by
      unfold sobolevMomentBound
      rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr hp),
        ENNReal.ofReal_mul (show 0 ≤ 4*p by positivity),
        ENNReal.ofReal_mul (show 0 ≤ (2*L*A)^(p-2) by positivity),
        hE',ENNReal.ofReal_mul (by norm_num : 0 ≤ (4:ℝ))]
      norm_num
    _ = _ := by
      congr 1
      rw [Real.mul_rpow (sobolevConstant_pos hL hp).le hA,
        sobolevConstant_power hL hp,
        Real.mul_rpow (show 0 ≤ 2*L by positivity) hA]
      have hpow : A^(p-2)*A^2 = A^p := by
        rw [← Real.rpow_two A,
          ← Real.rpow_add_of_nonneg hA (sub_nonneg.mpr hp.le) (by norm_num),
          show p-2+2 = p by ring]
      rw [show (2*L)^(p-2)*A^(p-2)*A^2 =
        (2*L)^(p-2)*(A^(p-2)*A^2) by ring,hpow]
      ring

/-- Finite strong moment gives the actual MemLp statement and
extended seminorm. In particular no default value of the Bochner
integral or of ENNReal.toReal can imply finite energy. -/
theorem memLp_of_powerMoment {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] (μ : Measure X) (f : X → F)
    (hf : AEStronglyMeasurable f μ) {p B : ℝ}
    (hp : 0 < p) (hB : 0 ≤ B)
    (h : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ) ≤ ENNReal.ofReal (B^p)) :
    MemLp f (ENNReal.ofReal p) μ ∧
      eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B := by
  have he : eLpNorm f (ENNReal.ofReal p) μ =
      (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ)^(1/p:ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hp.le]
    congr 1
    apply lintegral_congr
    intro x
    rw [← ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  have hnorm : eLpNorm f (ENNReal.ofReal p) μ ≤ ENNReal.ofReal B := by
    rw [he]
    calc
      _ ≤ (ENNReal.ofReal (B^p))^(1/p:ℝ) :=
        (ENNReal.rpow_le_rpow_iff (one_div_pos.mpr hp)).2 h
      _ = _ := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hB hp.le,
          ← ENNReal.rpow_mul,show p*(1/p) = 1 by field_simp [hp.ne'],
          ENNReal.rpow_one]
  exact ⟨⟨hf,hnorm.trans_lt ENNReal.ofReal_lt_top⟩,hnorm⟩

theorem sobolev_memLp_of_moment {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] (μ : Measure X) (f : X → F)
    (hf : AEStronglyMeasurable f μ) {p L : ℝ} (hp : 2 < p) (hL : 0 < L)
    (E : ℝ≥0∞) (hE : E < ⊤)
    (h : (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ) ≤ sobolevMomentBound L p E) :
    MemLp f (ENNReal.ofReal p) μ ∧
      eLpNorm f (ENNReal.ofReal p) μ ≤
        ENNReal.ofReal (sobolevConstant L p*Real.sqrt E.toReal) := by
  rw [sobolevMomentBound_factor hL hp E hE] at h
  exact memLp_of_powerMoment μ f hf (by linarith)
    (mul_nonneg (sobolevConstant_pos hL hp).le (Real.sqrt_nonneg _)) h

/-- The order-m charge on the original native model, without a
different Sobolev completion. -/
def nativeSobolevCharge (d m : ℕ) (Ω : Domain) :
    Field (model d Ω) → ℝ≥0∞ := by
  cases Ω
  · exact torusSq d m
  · exact wholeSq d m

/-- Homogeneous periodic embedding requires the exact zero Fourier
coefficient to vanish; there is no corresponding condition on R^d. -/
def sobolevZeroMode (d : ℕ) (Ω : Domain) :
    Field (model d Ω) → Prop := by
  cases Ω
  · exact fun u => torusFourier d u 0 = 0
  · exact fun _ => True

theorem sobolevExponent_gt_two (d m : ℕ) (hm0 : 0 < m) (hm : m < d) :
    2 < sobolevExponent d m := by
  unfold sobolevExponent
  have hdiff : 0 < ((d-m:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hm
  have hm' : (0:ℝ) < (m:ℝ) := by exact_mod_cast hm0
  apply (lt_div_iff₀ hdiff).2
  rw [Nat.cast_sub hm.le]
  linarith

/-- Both-domain strong homogeneous Lp embedding in the actual
native field space. This conclusion supplies MemLp and the norm
bound, rather than only the p-th moment inequality. -/
theorem GGH_DIMENSIONAL_HOMOGENEOUS_SOBOLEV_LP
    (d m : ℕ) (Ω : Domain) (hm0 : 0 < m) (hm : m < d) :
    ∃ C : ℝ,0 < C ∧ ∀ u : Field (model d Ω),
      sobolevZeroMode d Ω u → nativeSobolevCharge d m Ω u < ⊤ →
      MemLp (fun x => u x) (ENNReal.ofReal (sobolevExponent d m)) (model d Ω).μ ∧
      eLpNorm (fun x => u x) (ENNReal.ofReal (sobolevExponent d m)) (model d Ω).μ ≤
        ENNReal.ofReal (C*Real.sqrt (nativeSobolevCharge d m Ω u).toReal) := by
  have hp := sobolevExponent_gt_two d m hm0 hm
  cases Ω
  · obtain ⟨L,hL,h⟩ := GGH_PERIODIC_HOMOGENEOUS_SOBOLEV_MOMENT d m hm0 hm
    exact ⟨sobolevConstant L _,sobolevConstant_pos hL hp,fun u hmean hfin =>
      sobolev_memLp_of_moment (periodic d).μ (fun x => u x) u.aestronglyMeasurable
        hp hL (torusSq d m u) hfin (h u hmean hfin)⟩
  · obtain ⟨L,hL,h⟩ := GGH_EUCLIDEAN_HOMOGENEOUS_SOBOLEV_MOMENT d m hm0 hm
    exact ⟨sobolevConstant L _,sobolevConstant_pos hL hp,fun u _ hfin =>
      sobolev_memLp_of_moment volume (fun x => u x) u.aestronglyMeasurable
        hp hL (wholeSq d m u) hfin (h u hfin)⟩

private theorem realMoment_eq_FourierMoment {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (ρ b : Z → ℝ) (hb : ∀ z,0 ≤ b z) (m : ℕ) :
    realSpectralMoment μ ρ b m = FourierMoment μ ρ b m := by
  unfold realSpectralMoment FourierMoment
  apply lintegral_congr
  intro z
  rw [← ENNReal.ofReal_mul (sq_nonneg _),mul_comm]

/-- Actual periodic spectral half-order interpolation. The zero
mode is absent from the homogeneous charge and the Parseval sum. -/
theorem torusSq_one_interpolation (d : ℕ) (u : Field (periodic d))
    (hmean : torusFourier d u 0 = 0) :
    torusSq d 1 u ≤
      (ENNReal.ofReal (‖u‖^2))^(1/2:ℝ)*(torusSq d 2 u)^(1/2:ℝ) := by
  let b (k : TorusMode d) := ‖torusFourier d u k‖
  have hb : Measurable b := Measurable.of_discrete
  have H := realSpectralMoment_one_le
    (Measure.count : Measure (TorusMode d)) (latticeRadius d) b
    (latticeRadius_measurable d).aemeasurable hb.aemeasurable
    (latticeRadius_nonneg d) (fun _ => norm_nonneg _)
  have he (m : ℕ) :
      realSpectralMoment Measure.count (latticeRadius d) b m =
        torusSq d m u :=
    (realMoment_eq_FourierMoment _ _ _ (fun _ => norm_nonneg _) m).trans
      (torusFourierMoment_eq d m u hmean)
  have h0 : torusSq d 0 u = ENNReal.ofReal (‖u‖^2) := by
    rw [← torusFourier_parseval d u]
    unfold torusSq
    apply tsum_congr
    intro k
    by_cases hk : k = 0
    · subst k
      simp [hmean]
    · simp [hk]
  rw [he 1,he 0,he 2,h0] at H
  exact H

theorem nativeSobolev_half_interpolation (d : ℕ) (Ω : Domain)
    (u : Field (model d Ω)) (hmean : sobolevZeroMode d Ω u) :
    nativeSobolevCharge d 1 Ω u ≤
      (ENNReal.ofReal (‖u‖^2))^(1/2:ℝ)*
        (nativeSobolevCharge d 2 Ω u)^(1/2:ℝ) := by
  cases Ω
  · exact torusSq_one_interpolation d u hmean
  · exact wholeSq_one_interpolation d u

/-- In particular the half-order charge is finite under the actual
order-one gradient-energy assumption, before taking its real square
root. -/
theorem nativeSobolev_half_energy (d : ℕ) (Ω : Domain)
    (u : Field (model d Ω)) (hmean : sobolevZeroMode d Ω u)
    (hfin : nativeSobolevCharge d 2 Ω u < ⊤) :
    nativeSobolevCharge d 1 Ω u < ⊤ ∧
      (nativeSobolevCharge d 1 Ω u).toReal ≤
        ‖u‖*Real.sqrt (nativeSobolevCharge d 2 Ω u).toReal := by
  have H := nativeSobolev_half_interpolation d Ω u hmean
  have hb := ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ)) hfin.ne)
  refine ⟨H.trans_lt hb,?_⟩
  have h := ENNReal.toReal_mono hb.ne H
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal (sq_nonneg _),
    ← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)] at h
  exact h

theorem sobolevExponent_midpoint (d : ℕ) (hd : 2 ≤ d) :
    sobolevExponent d (d-1) = 2*(d:ℝ) := by
  have he : d-(d-1) = 1 := by omega
  simp [sobolevExponent,he]

theorem sobolevExponent_half (d : ℕ) (hd : 2 ≤ d) :
    sobolevExponent d 1 = 2*(d:ℝ)/((d:ℝ)-1) := by
  unfold sobolevExponent
  rw [Nat.cast_sub (show 1 ≤ d by omega),Nat.cast_one]

/-- Midpoint and energy embeddings with constants fixed before any
velocity is chosen. The two exponents are exactly the spatial
Serrin pair, not nearby subcritical exponents. -/
theorem GGH_DIMENSIONAL_SERRIN_LP
    (d : ℕ) (hd : 2 ≤ d) (Ω : Domain) :
    ∃ C₁ C₂ : ℝ,0 < C₁ ∧ 0 < C₂ ∧
      (∀ u : Field (model d Ω),sobolevZeroMode d Ω u →
        midpoint d Ω u < ⊤ →
        MemLp (fun x => u x) (ENNReal.ofReal (2*(d:ℝ))) (model d Ω).μ ∧
        eLpNorm (fun x => u x) (ENNReal.ofReal (2*(d:ℝ))) (model d Ω).μ ≤
          ENNReal.ofReal (C₁*Real.sqrt (midpoint d Ω u).toReal)) ∧
      (∀ w : Field (model d Ω),sobolevZeroMode d Ω w →
        nativeSobolevCharge d 2 Ω w < ⊤ →
        MemLp (fun x => w x) (ENNReal.ofReal (2*(d:ℝ)/((d:ℝ)-1))) (model d Ω).μ ∧
        eLpNorm (fun x => w x) (ENNReal.ofReal (2*(d:ℝ)/((d:ℝ)-1))) (model d Ω).μ ≤
          ENNReal.ofReal (C₂*Real.sqrt (‖w‖*Real.sqrt
            (nativeSobolevCharge d 2 Ω w).toReal))) := by
  obtain ⟨C₁,hC₁,h₁⟩ := GGH_DIMENSIONAL_HOMOGENEOUS_SOBOLEV_LP
    d (d-1) Ω (by omega) (by omega)
  obtain ⟨C₂,hC₂,h₂⟩ := GGH_DIMENSIONAL_HOMOGENEOUS_SOBOLEV_LP d 1 Ω
    (by norm_num) (by omega)
  have he (u : Field (model d Ω)) : nativeSobolevCharge d (d-1) Ω u =
      midpoint d Ω u := by cases Ω <;> rfl
  refine ⟨C₁,C₂,hC₁,hC₂,?_,?_⟩
  · intro u hm hf
    have H := h₁ u hm (by rwa [he])
    simpa only [sobolevExponent_midpoint d hd,he] using H
  · intro w hm hf
    obtain ⟨hfin,hinterp⟩ := nativeSobolev_half_energy d Ω w hm hf
    obtain ⟨hmem,hnorm⟩ := h₂ w hm hfin
    rw [sobolevExponent_half d hd] at hmem hnorm
    exact ⟨hmem,hnorm.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinterp) hC₂.le))⟩

#check @GGH_DIMENSIONAL_HOMOGENEOUS_SOBOLEV_LP
#check @nativeSobolev_half_energy
#check @GGH_DIMENSIONAL_SERRIN_LP

end
end AttackOnStokes.Bridges.DimensionalGGHMMSM.O5
