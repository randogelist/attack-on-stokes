import Spine.Bridges.O2PeriodicCapComplement
import Mathlib.Data.Int.Interval

/-!
# O2: identify the actual bounded Fourier caps

Full Parseval is used for the native kinetic and gradient energies.
Subtract only a finite complementary multiplier. In particular a
divergent uncapped critical norm is never converted to a real number.
The capped charge is identified a.e. with a real, integrable physical
difference expression, and the time-weight absorption is summed using
genuinely summable capped modes.

This is a source candidate. The all-high nonlinear depletion and the
native compiler checks remain separate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace AttackOnStokes.Bridges.O2PeriodicCapCalibration

open MeasureTheory Set Filter
open scoped ENNReal BigOperators InnerProductSpace Interval
open D3_QFB.EnergyPath WeakQFDimensional DimensionalGGHMMSM
open O2PeriodicSignedWork O2PeriodicKineticCalibration O2PeriodicGradientReadout
open O2PeriodicKineticDecay O2PeriodicLateWindow O2PeriodicKineticDefect
open O2PeriodicCappedEnergyCore O2PeriodicCapComplement

noncomputable section

/-- All modes below a fixed cap are contained in a finite lattice box.
The box may contain additional modes, which have zero correction. -/
theorem exists_cap_cover (d : ℕ) (R : ℝ) :
    ∃ F : Finset (Lattice d), ∀ k ∉ F, R ≤ waveRadius d k := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt R
  let I : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)
  let F : Finset (Lattice d) :=
    Finset.univ.image (fun f : Fin d → ↥I => fun i => (f i).val)
  refine ⟨F,?_⟩
  intro k hk
  apply le_of_not_gt
  intro hlt
  have H (i : Fin d) : k i ∈ I := by
    have H₁ : ‖(latticeVector d k) i‖ ≤ ‖latticeVector d k‖ :=
      PiLp.norm_apply_le _ _
    have H₂ : ‖latticeVector d k‖ ≤ waveRadius d k :=
      le_mul_of_one_le_left (norm_nonneg _) FourierScale.one_le_two_pi
    have H₃ : |(k i : ℝ)| < (N:ℝ) := by
      change ‖(k i : ℝ)‖ ≤ ‖latticeVector d k‖ at H₁
      rw [Real.norm_eq_abs] at H₁
      exact (H₁.trans H₂).trans_lt (hlt.trans hN)
    have hlow : -(N:ℝ) ≤ (k i : ℝ) := by
      linarith [(neg_abs_le (k i : ℝ))]
    have hhigh : (k i : ℝ) ≤ (N:ℝ) := (le_abs_self _).trans H₃.le
    change k i ∈ Finset.Icc (-(N:ℤ)) (N:ℤ)
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hlow,by exact_mod_cast hhigh⟩
  apply hk
  exact Finset.mem_image.mpr ⟨fun i => ⟨k i,H i⟩,Finset.mem_univ _,rfl⟩

theorem kinetic_modes_hasSum (d : ℕ) (a : Field (periodic d))
    (hmean : (∫ x, a x ∂(periodic d).μ)=0) :
    HasSum (fun k : Lattice d => modeSq d 0 a k) (‖a‖^2) := by
  classical
  have hz := zero_mode_of_mean d a hmean
  apply HasSum.congr_fun (vector_parseval d a)
  intro k
  by_cases hk : k=0
  · simp [modeSq,hk,hz]
  · simp [modeSq,hk]

/-- Full gradient Parseval, from the actual weak derivative coefficient
readout. This strengthens the finite gradient Bessel bound to equality. -/
theorem gradient_modes_hasSum (d : ℕ) (a : Field (periodic d))
    (g : Fin d → Field (periodic d)) (G : GradientReadout d a g) :
    HasSum (fun k : Lattice d => modeSq d 2 a k) (∑ i : Fin d, ‖g i‖^2) := by
  classical
  have H (F : Finset (Fin d)) :
      HasSum (fun k : Lattice d => ∑ i ∈ F, ‖torusFourier d (g i) k‖^2)
        (∑ i ∈ F, ‖g i‖^2) := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert i F hi ih =>
      simp only [Finset.sum_insert hi]
      exact (vector_parseval d (g i)).add ih
  apply HasSum.congr_fun (H Finset.univ)
  intro k
  by_cases hk : k=0
  · subst k
    simp [modeSq,G]
  · simp only [modeSq,hk,if_false]
    rw [waveRadius_sq,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [G i k,norm_smul,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]

/-- Capping any summable physical spectral energy is exactly a constant
multiple of the total minus its finite complementary correction. -/
theorem bounded_cap_hasSum {ι : Type*} (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (r f : ι → ℝ) (hr : ∀ k, 0 ≤ r k) (E : ℝ)
    (h : HasSum f E) (F : Finset ι)
    (cover : ∀ k ∉ F, R ≤ r k) :
    HasSum (fun k => capWeight q R (r k)*f k)
      (R^q*E-∑ k ∈ F, deficitWeight q R (r k)*f k) := by
  classical
  let l (k : ι) := deficitWeight q R (r k)*f k
  have hl (k : ι) (hk : k ∉ F) : l k=0 := by
    have H : R^q ≤ (r k)^q := pow_le_pow_left₀ hR (cover k hk) _
    simp [l,deficitWeight,capWeight,min_eq_right H]
  have hL : HasSum l (∑ k ∈ F,l k) :=
    hasSum_sum_of_ne_finset_zero hl
  have H := (h.mul_left (R^q)).sub hL
  apply HasSum.congr_fun H
  intro k
  have hs := cap_split q R (r k)
  dsimp only [l]
  linear_combination -(f k)*hs

theorem capCoefficient_mode (d q m : ℕ) (R : ℝ)
    (u : Field (periodic d)) (k : Lattice d) :
    capCoefficient d q R k * modeSq d (q+m) u k =
      deficitWeight q R (waveRadius d k)*modeSq d m u k := by
  classical
  by_cases hk : k=0
  · simp [capCoefficient,modeSq,hk]
  · have hpos : 0 < waveRadius d k := zero_lt_one.trans_le (waveRadius_one d hk)
    have hn : waveRadius d k^q ≠ 0 := pow_ne_zero _ hpos.ne'
    simp only [capCoefficient,modeSq,hk,if_false,pow_add]
    field_simp [hn] <;> ring

def capMode (d q m : ℕ) (R : ℝ) (u : Field (periodic d)) (k : Lattice d) : ℝ :=
  capWeight q R (waveRadius d k)*modeSq d m u k

theorem capMode_nonneg (d q m : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (u : Field (periodic d)) (k : Lattice d) : 0 ≤ capMode d q m R u k :=
  mul_nonneg (cap_nonneg q hR (waveRadius_nonneg d k)) (modeSq_nonneg d m u k)

theorem cap_modes_of_total (d q m : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (u : Field (periodic d)) (E : ℝ)
    (h : HasSum (fun k : Lattice d => modeSq d m u k) E)
    (F : Finset (Lattice d)) (cover : ∀ k ∉ F,R ≤ waveRadius d k) :
    HasSum (fun k => capMode d q m R u k)
      (R^q*E-finiteCorrection d (q+m) F (capCoefficient d q R) u) := by
  unfold finiteCorrection
  simp_rw [capCoefficient_mode]
  exact bounded_cap_hasSum q hR (waveRadius d) (fun k => modeSq d m u k)
    (waveRadius_nonneg d) E h F cover

/-- The nonnegative extended Fourier sum of a summable real sequence
agrees with its genuine real sum. No use of an undefined real series. -/
theorem ofReal_sum_of_hasSum {ι : Type*} {f : ι → ℝ} {E : ℝ}
    (hn : ∀ k,0 ≤ f k) (h : HasSum f E) :
    (∑' k, ENNReal.ofReal (f k)) = ENNReal.ofReal E := by
  classical
  let A := ∑' k, ENNReal.ofReal (f k)
  have hup : A ≤ ENNReal.ofReal E := by
    unfold A
    rw [ENNReal.tsum_eq_iSup_sum]
    apply iSup_le
    intro F
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => hn k)]
    exact ENNReal.ofReal_le_ofReal (sum_le_hasSum F (fun k _ => hn k) h)
  have hfin : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hup
  have hlower : E ≤ A.toReal := by
    apply (isLUB_hasSum hn h).2
    rintro _ ⟨F,rfl⟩
    have hF : ENNReal.ofReal (∑ k ∈ F,f k) ≤ A := by
      unfold A
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => hn k),ENNReal.tsum_eq_iSup_sum]
      exact le_iSup (fun G : Finset ι => ∑ k ∈ G, ENNReal.ofReal (f k)) F
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun k _ => hn k))] using
      ENNReal.toReal_mono hfin hF
  apply le_antisymm hup
  simpa only [ENNReal.ofReal_toReal hfin] using ENNReal.ofReal_le_ofReal hlower

/-- All-time kinetic cap calibration on the original physical path. -/
theorem correctedEnergy_hasSum {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (F : Finset (Lattice d)) (cover : ∀ k ∉ F,R ≤ waveRadius d k)
    {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k => capMode d q 0 R (p.1 t) k)
      (correctedEnergy p q (R^q) F (capCoefficient d q R) t) := by
  have hm : (∫ x, p.1 t x ∂(periodic d).μ)=0 :=
    (integral_congr_ae (p.2.represents t ht)).trans (p.2.mean rfl t ht)
  simpa only [correctedEnergy,Nat.add_zero] using
    cap_modes_of_total d q 0 hR (p.1 t) (‖p.1 t‖^2)
      (kinetic_modes_hasSum d (p.1 t) hm) F cover

/-- Actual gradient and capped dissipation agree a.e., through the
original weak derivative witnesses. -/
theorem correctedDissipation_hasSum {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (F : Finset (Lattice d)) (cover : ∀ k ∉ F,R ≤ waveRadius d k) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)),
      HasSum (fun k => capMode d q 2 R (p.1 t) k)
        (correctedDissipation p q (R^q) F (capCoefficient d q R) t) := by
  filter_upwards [native_gradient_readout d ν a p] with t ht
  obtain ⟨g,same,G⟩ := ht
  have H := gradient_modes_hasSum d (p.1 t) g G
  rw [gradient_norm_readout g (p.2.grad t) same] at H
  exact cap_modes_of_total d q 2 hR (p.1 t) _ H F cover

theorem cappedCharge_modes (d q : ℕ) (R : ℝ) (u : Field (periodic d)) :
    cappedCharge d q R u = ∑' k : Lattice d, ENNReal.ofReal (capMode d q 2 R u k) := by
  classical
  unfold cappedCharge
  apply tsum_congr
  intro k
  by_cases hk : k=0
  · simp [capMode,modeSq,hk]
  · simp only [capMode,modeSq,hk,if_false]
    congr 1
    ring

theorem cappedCharge_eq_corrected_ae {d : ℕ} {ν : ℝ} {a : Field (periodic d)}
    (p : LHPath (periodic d) ν a) (q : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (F : Finset (Lattice d)) (cover : ∀ k ∉ F,R ≤ waveRadius d k) :
    ∀ᵐ t ∂volume.restrict (Ici (0:ℝ)), cappedCharge d q R (p.1 t) =
      ENNReal.ofReal (correctedDissipation p q (R^q) F (capCoefficient d q R) t) := by
  filter_upwards [correctedDissipation_hasSum p q hR F cover] with t ht
  rw [cappedCharge_modes]
  exact ofReal_sum_of_hasSum (capMode_nonneg d q 2 hR (p.1 t)) ht

/-- Sum the signed scalar cap absorption across genuinely summable
kinetic and gradient modes, at a good physical gradient time. -/
theorem cap_absorption_of_sums (d q : ℕ) {R ν s : ℝ}
    (hR : 0 ≤ R) (hν : 0 < ν) (hs : s ∈ Icc (0:ℝ) 1)
    (u : Field (periodic d)) (e E D : ℝ)
    (he : HasSum (fun k : Lattice d => modeSq d 0 u k) e)
    (hE : HasSum (fun k => capMode d q 0 R u k) E)
    (hD : HasSum (fun k => capMode d q 2 R u k) D) :
    momentRate q 1 s*E ≤ ν*momentWeight q 1 s*D+weightError q ν 1*e := by
  classical
  apply hasSum_le _ (hE.mul_left (momentRate q 1 s))
    ((hD.mul_left (ν*momentWeight q 1 s)).add (he.mul_left (weightError q ν 1)))
  intro k
  by_cases hk : k=0
  · simp [capMode,modeSq,hk]
  · simp only [capMode,modeSq,hk,if_false,pow_zero,one_mul]
    have H := mul_le_mul_of_nonneg_right
      (capped_time_absorption q hν hR (waveRadius_nonneg d k) hs)
      (sq_nonneg ‖torusFourier d u k‖)
    convert H using 1 <;> ring

#check @exists_cap_cover
#check @gradient_modes_hasSum
#check @cappedCharge_eq_corrected_ae
#check @cap_absorption_of_sums

end
end AttackOnStokes.Bridges.O2PeriodicCapCalibration
