import MMSMPhysical.LocalNative.Deterministic.main
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Filter Set FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
open CXCore
variable {d : ℕ}

namespace TorusEvaluation
open AttackOnStokes.Bridges.D2_TORUS

-- Two elementary counting-measure estimates, local to the original Torus file.
private theorem radius_sq (k : Mode d) :
    (lattice d).ρ k ^ 2 = 4 * Real.pi ^ 2 * Primes.squaredRadius k := by
  have he : (latticeSq k : ℝ) = Primes.squaredRadius k := by
    simp [latticeSq,Primes.squaredRadius]
  have hp : 0 ≤ (latticeSq k : ℝ) := by
    rw [he]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (2 * Real.pi * Real.sqrt (latticeSq k : ℝ)) ^ 2 = _
  rw [mul_pow,Real.sq_sqrt hp,he]
  ring

private theorem coord (k : Mode d) (i : Fin d) : |(k i : ℝ)| ≤ (lattice d).ρ k := by
  apply (sq_le_sq₀ (abs_nonneg _) ((lattice d).nonneg _)).mp
  rw [sq_abs, radius_sq]
  have hs : (k i : ℝ) ^ 2 ≤ Primes.squaredRadius k :=
    Finset.single_le_sum (fun j _ => sq_nonneg (k j : ℝ)) (Finset.mem_univ i)
  exact hs.trans (le_mul_of_one_le_left ((sq_nonneg _).trans hs)
    (by nlinarith [Real.pi_gt_three]))

private theorem fiber_bound (y : (lattice d).X) (k : Mode d) : ‖y.val k‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [(lattice d).mass]
  change _ ≤ ∫⁻ l, ENNReal.ofReal (‖y.val l‖ ^ 2) ∂Measure.count
  rw [lintegral_count, ENNReal.tsum_eq_iSup_sum]
  exact le_iSup_of_le ({k} : Finset (Mode d)) (by simp)

def coordinate (k : Mode d) (i : Fin d) : (lattice d).X →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun x => x.val k i
       map_add' := by
         intro x y
         have h := Measure.ae_count_iff.mp
           (show ∀ᵐ l ∂Measure.count, (x.val + y.val) l = x.val l + y.val l from
             Lp.coeFn_add x.val y.val) k
         change (x.val + y.val) k i = _
         rw [h, PiLp.add_apply]
       map_smul' := by
         intro c x
         have h := Measure.ae_count_iff.mp
           (show ∀ᵐ l ∂Measure.count, (c • x.val) l = c • x.val l from
             Lp.coeFn_smul c x.val) k
         change (c • x.val) k i = c • x.val k i
         rw [h, PiLp.smul_apply] } : (lattice d).X →ₗ[ℝ] ℂ) 1
    (by intro x; rw [one_mul]; exact (PiLp.norm_apply_le (x.val k) i).trans (fiber_bound x k))

def component (k : Mode d) (i : Fin d) : (lattice d).X →L[ℝ] ℂ :=
  ((Real.sqrt ((lattice d).bessel k ^ d))⁻¹ * ((lattice d).bessel k ^ (d+1))⁻¹) •
    coordinate k i

theorem majorant (i : Fin d) : Summable (fun k : Mode d => ‖component k i‖) := by
  let C := ((d : ℝ) + 1) ^ (d+1)
  refine Summable.of_nonneg_of_le (fun k => (component k i).opNorm_nonneg) ?_
    ((inverse_weight_summable d).mul_left C)
  intro k
  let b := (lattice d).bessel k
  have hb : 1 ≤ b := (lattice d).one_le_bessel k
  have hp : 0 < b := zero_lt_one.trans_le hb
  have hq : 1 ≤ Real.sqrt (b ^ d) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (one_le_pow₀ hb))
  have hs : (∑ j, |(k j : ℝ)|) ≤ d * b := by
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun j _ => (coord k j).trans (rho_le_bessel (lattice d) k))
  have hw : Primes.weight (d+1) k ≤ C * b ^ (d+1) := by
    dsimp only [Primes.weight, C]
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    linarith
  have hw' : 0 < Primes.weight (d+1) k := by unfold Primes.weight; positivity
  have hC : 0 ≤ C * (Primes.weight (d+1) k)⁻¹ :=
    mul_nonneg (by unfold C; positivity) (inv_nonneg.mpr hw'.le)
  refine (component k i).opNorm_le_bound hC ?_
  intro x
  change ‖((Real.sqrt (b ^ d))⁻¹ * (b ^ (d+1))⁻¹) • x.val k i‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul ?_ ((PiLp.norm_apply_le (x.val k) i).trans (fiber_bound x k))
    (norm_nonneg _) hC
  refine (mul_le_of_le_one_left (by positivity : 0 ≤ (b ^ (d+1))⁻¹)
    (inv_le_one_of_one_le₀ hq)).trans ?_
  rw [← div_eq_mul_inv, le_div_iff₀ hw', inv_mul_le_iff₀ (by positivity : 0 < b^(d+1)),
    mul_comm (b^(d+1))]
  exact hw

theorem phase (x : Periodic.Space d) (k : Mode d) :
    Translation.χ (lattice d) (fun j => x j) k =
      UnitAddTorus.mFourier k (Periodic.quotientPoint x) := by
  change Complex.exp (Complex.I * ((∑ j, 2 * Real.pi * (k j : ℝ) * x j : ℝ) : ℂ)) =
    ∏ j : Fin d, fourier (k j) (x j : UnitAddCircle)
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_sum,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem component_spec (hd : 2 ≤ d) {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore)
    (x : Periodic.Space d) (k : Mode d) (i : Fin d) :
    component k i (Translation.op (TP d hd) (fun j => x j) ((lattice d).higher (d+1) z)) =
      UnitAddTorus.mFourier k (Periodic.quotientPoint x) * coefficients (lattice d) z k i := by
  let b := (lattice d).bessel k
  let y := (lattice d).higher (d+1) z
  let v := Translation.op (TP d hd) (fun j => x j) y
  have he : v.val k = Translation.χ (lattice d) (fun j => x j) k • y.val k :=
    Measure.ae_count_iff.mp (Translation.op_ae (TP d hd) (fun j => x j) y) k
  have hh : y.val k = b^(d+1) • z.val k :=
    Measure.ae_count_iff.mp (higher_spec (lattice d) hz (d+1)) k
  change ((Real.sqrt (b ^ d))⁻¹ * (b ^ (d+1))⁻¹) • v.val k i =
    _ * ((Real.sqrt (b ^ d))⁻¹ • z.val k) i
  have hn : ((b ^ (d+1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_pos ((lattice d).bessel_pos k) (d+1)).ne'
  rw [he,phase,hh]
  simp only [PiLp.smul_apply,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul,
    Complex.ofReal_inv]
  have cancel (a c v t : ℂ) (ht : t ≠ 0) :
      a * t⁻¹ * (c * (t * v)) = c * (a * v) := by
    calc
      _ = t⁻¹ * t * (c * (a * v)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ ht,one_mul]
  exact cancel _ _ _ _ hn

def extract (i : Fin d) : (lattice d).X →L[ℝ] ℝ :=
  Complex.reCLM.comp (∑' k : Mode d, component k i)

theorem extract_spec (hd : 2 ≤ d) {z : (lattice d).X} (hz : z ∈ (lattice d).smoothCore)
    (x : Periodic.Space d) (i : Fin d) :
    extract i (Translation.op (TP d hd) (fun j => x j) ((lattice d).higher (d+1) z)) =
      torusVelocity z (Periodic.quotientPoint x) i := by
  let y := Translation.op (TP d hd) (fun j => x j) ((lattice d).higher (d+1) z)
  let L := ContinuousLinearMap.apply ℝ ℂ y
  change (L (∑' k : Mode d, component k i)).re =
    (∑' k, UnitAddTorus.mFourier k (Periodic.quotientPoint x) *
      coefficients (lattice d) z k i).re
  rw [L.map_tsum (Summable.of_norm (majorant i))]
  exact congrArg Complex.re (tsum_congr fun k => component_spec hd hz x k i)

theorem surj (y : Periodic.Torus d) : ∃ x : Periodic.Space d, Periodic.quotientPoint x = y := by
  have h (j : Fin d) : ∃ r ∈ Icc (0 : ℝ) 1, (r : UnitAddCircle) = y j := by
    change y j ∈ ((↑) : ℝ → UnitAddCircle) '' Icc (0 : ℝ) 1
    rw [show ((↑) : ℝ → UnitAddCircle) '' Icc (0 : ℝ) 1 = univ by
      simpa only [zero_add] using AddCircle.coe_image_Icc_eq (1 : ℝ) 0]
    exact mem_univ _
  choose x _hx he using h
  exact ⟨WithLp.toLp 2 x, funext he⟩

end TorusEvaluation

end MMSMPhysical.LocalNative.Deterministic.PW
end
