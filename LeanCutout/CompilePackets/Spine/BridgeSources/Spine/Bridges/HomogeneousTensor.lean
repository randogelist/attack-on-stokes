import Spine.Bridges.LatticeCriticalKernel
import Spine.Bridges.SpatialTensor
namespace AttackOnStokes.Bridges.HomogeneousTensor
open MeasureTheory Set FourierTrace FourierProduct SobolevProduct
open scoped ENNReal
noncomputable section

private theorem factor_sq (e : ℕ) {a : ℝ} (ha : 0 ≤ a) : factor e a^2=ENNReal.ofReal (a^e) := by
  rw [factor,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (pow_nonneg ha _)]

private theorem cancel (e : ℕ) {a : ℝ} (ha : 0 < a) : factor e a*factor e a⁻¹=1 := by
  simp only [factor,← ENNReal.ofReal_mul (Real.sqrt_nonneg _),← Real.sqrt_mul (pow_nonneg ha.le _),inv_pow,mul_inv_cancel₀ (pow_ne_zero _ ha.ne'),Real.sqrt_one,ENNReal.ofReal_one]

variable {Ω : Type*} [NormedAddCommGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω] [SecondCountableTopology Ω]
  (μ : Measure Ω) [SFinite μ] [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

private def K (ρ : Ω → ℝ) (q p : ℕ) (z x : Ω) := factor q (ρ z)*factor p (ρ x)⁻¹*factor p (ρ (z-x))⁻¹
private def dens (ρ : Ω → ℝ) (p : ℕ) (z x : Ω) := (ρ x)⁻¹^p*(ρ (z-x))⁻¹^p

omit [BorelSpace Ω] [SecondCountableTopology Ω] [SFinite μ] [μ.IsAddRightInvariant] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] in
private theorem row (ρ : Ω → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (q p : ℕ) (z : Ω) :
    (∫⁻ x, K ρ q p z x ^2 ∂μ) = ENNReal.ofReal ((ρ z)^q)*(∫⁻ x, ENNReal.ofReal (dens ρ p z x) ∂μ) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr; intro x
  simp only [K,dens,mul_pow,factor_sq _ (hρ _),factor_sq _ (inv_nonneg.mpr (hρ _)),ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (hρ _)) _),mul_assoc]

theorem calibrated (ρ : Ω → ℝ) (hr : Measurable ρ) (hρ : ∀ x, 0 ≤ ρ x) (q p : ℕ) (C : ℝ≥0∞)
    (bound : ∀ z, ENNReal.ofReal ((ρ z)^q)*(∫⁻ x, ENNReal.ofReal (dens ρ p z x) ∂μ) ≤ C)
    (a b : Ω → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b)
    (za : ∀ᵐ x ∂μ, ρ x=0 → a x=0) (zb : ∀ᵐ x ∂μ, ρ x=0 → b x=0) :
    energy μ ρ q (envelope μ a b) ≤ C*energy μ ρ p a*energy μ ρ p b := by
  let A (x : Ω) := factor p (ρ x)*a x
  let B (x : Ω) := factor p (ρ x)*b x
  have Kmeas : Measurable (Function.uncurry (K ρ q p)) := by unfold K factor Function.uncurry; fun_prop
  have H := boundAtOutput (μ:=μ) (K ρ q p) A B C Kmeas (by dsimp [A,factor]; fun_prop) (by dsimp [B,factor]; fun_prop)
    (fun z => (row μ ρ hρ q p z).le.trans (bound z))
  have restore (v : ℝ≥0∞) (x : Ω) (h : ρ x=0 → v=0) : (factor p (ρ x)*v)*factor p (ρ x)⁻¹=v := by
    by_cases hz : ρ x=0
    · simp [h hz]
    · rw [mul_right_comm,cancel _ (lt_of_le_of_ne (hρ x) (Ne.symm hz)),one_mul]
  have E (z : Ω) : convolutionPart μ (K ρ q p) A B z = factor q (ρ z)*envelope μ a b z := by
    rw [envelope,← lintegral_const_mul' _ _ (by unfold factor; finiteness)]
    apply lintegral_congr_ae
    have pres : MeasurePreserving (fun x => z-x) μ μ := by simpa only [Function.comp_def,sub_eq_add_neg] using (measurePreserving_add_left μ z).comp (Measure.measurePreserving_neg μ)
    filter_upwards [za,pres.quasiMeasurePreserving.ae zb] with x hx hy
    change (A x*B (z-x))*(factor q (ρ z)*factor p (ρ x)⁻¹*factor p (ρ (z-x))⁻¹) = _
    calc _ = factor q (ρ z) * ((A x*factor p (ρ x)⁻¹)*(B (z-x)*factor p (ρ (z-x))⁻¹)) := by ac_rfl
         _ = _ := by rw [show A x*factor p (ρ x)⁻¹=a x from restore _ _ hx,show B (z-x)*factor p (ρ (z-x))⁻¹=b (z-x) from restore _ _ hy]
  simpa only [E,energy,A,B] using H

private theorem lifted {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (r : ℝ) (h : 0 ≤ r) (C : ℝ) (f : Ω → ℝ)
    (hn : ∀ x, 0 ≤ f x) (hi : Integrable f μ) (hc : r*(∫ x, f x ∂μ) ≤ C) :
    ENNReal.ofReal r*(∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal C := by
  rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall hn),← ENNReal.ofReal_mul h]
  exact ENNReal.ofReal_le_ofReal hc

theorem euclidean (d : ℕ) (a b : FourierTrace.Euclidean (d+3) → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b) :
    energy volume CriticalKernel.length (d+1) (envelope volume a b) ≤ ENNReal.ofReal (CriticalKernel.constantSq d)*
      energy volume CriticalKernel.length (d+2) a*energy volume CriticalKernel.length (d+2) b := by
  let ρ := @CriticalKernel.length (d+3)
  have hρ (z : Euclidean (d+3)) : 0 ≤ ρ z := by dsimp [ρ,CriticalKernel.length]; positivity
  refine calibrated volume ρ (measurable_const.mul measurable_norm) hρ _ _ _ ?_ a b ha hb ?_ ?_
  · intro z; by_cases hz : z=0
    · subst z; simp [ρ,CriticalKernel.length]
    · obtain ⟨hi,hc⟩ := (CriticalKernel.euclidean_kernel d).2 z hz
      exact lifted volume _ (pow_nonneg (hρ z) _) _ (CriticalKernel.physical (d+2) z) (fun x => by dsimp [CriticalKernel.physical,CriticalKernel.length]; positivity) hi hc
  all_goals
    filter_upwards [show ∀ᵐ z ∂(volume : Measure (Euclidean (d+3))), z≠0 by rw [ae_iff]; simp] with z hz
    intro h; exact False.elim ((show 0 < ρ z by dsimp [ρ,CriticalKernel.length]; positivity).ne' h)

theorem periodic (d : ℕ) (a b : LatticeCriticalKernel.G (d+3) → ℝ≥0∞) (za : a 0=0) (zb : b 0=0) :
    let ρ := fun k : LatticeCriticalKernel.G (d+3) => CriticalKernel.length (LatticeCriticalKernel.point k)
    energy Measure.count ρ (d+1) (envelope Measure.count a b) ≤ ENNReal.ofReal (LatticeCriticalKernel.constantSq d)*
      energy Measure.count ρ (d+2) a*energy Measure.count ρ (d+2) b := by
  let ρ := fun k : LatticeCriticalKernel.G (d+3) => CriticalKernel.length (LatticeCriticalKernel.point k)
  have hp (k : LatticeCriticalKernel.G (d+3)) : 0 ≤ ρ k := by dsimp [ρ,CriticalKernel.length]; positivity
  have nz (x : LatticeCriticalKernel.G (d+3)) (hx : ρ x=0) : x=0 := by
    have he : LatticeCriticalKernel.point x=0 := by simpa [ρ,CriticalKernel.length,Real.pi_ne_zero] using hx
    ext i; have := congrArg (fun v : Euclidean (d+3) => v i) he
    simpa [LatticeCriticalKernel.point] using this
  refine calibrated Measure.count ρ (measurable_of_countable _) hp _ _ _ ?_ a b (measurable_of_countable _) (measurable_of_countable _) ?_ ?_
  · intro z; by_cases hz : z=0
    · subst z; simp [ρ,CriticalKernel.length]
    · obtain ⟨sum,hc⟩ := (LatticeCriticalKernel.lattice_kernel d).2 z hz
      let F := fun x => CriticalKernel.physical (d+2) (LatticeCriticalKernel.point z) (LatticeCriticalKernel.point x)
      have pos (x) : 0 ≤ F x := by dsimp [F,CriticalKernel.physical,CriticalKernel.length]; positivity
      have e (x) : dens ρ (d+2) z x = F x := by simp [dens,ρ,F,CriticalKernel.physical]
      simp_rw [e]; rw [lintegral_count,← ENNReal.ofReal_tsum_of_nonneg pos sum,← ENNReal.ofReal_mul (pow_nonneg (hp z) _)]
      exact ENNReal.ofReal_le_ofReal hc
  · exact .of_forall fun x h => (nz x h) ▸ za
  · exact .of_forall fun x h => (nz x h) ▸ zb

#print axioms euclidean
#print axioms periodic
end
end AttackOnStokes.Bridges.HomogeneousTensor