import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PrimeHeatPrincipalBridge.Spine.UniformEnergy

/-! The Taylor coefficients of the polynomial error are finite sums of
shifts of a single sequence, independent of the trial polynomial. -/

set_option autoImplicit false
noncomputable section

namespace PrimeRadialHeatIsometry.PrincipalBridge

open OverflowResidueRH

def baseCoeff (n : ℕ) : ℂ :=
  iteratedDeriv n diskProfile 0 / (n.factorial : ℂ)

private theorem base_differentiable :
    DifferentiableOn ℂ diskProfile (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hnorm : ‖z‖ < 1 := by simpa [Metric.mem_ball] using hz
  have hne : 1 - z ≠ 0 := by
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hnorm
    exact lt_irrefl _ hnorm
  have hsub : DifferentiableAt ℂ (fun w : ℂ => 1 - w) z := by fun_prop
  have hc : DifferentiableAt ℂ cayley z := hsub.inv hne
  have hx := (entireRiemannXi_differentiable (cayley z)).comp z hc
  have hg := (Complex.differentiable_Gammaℝ_inv (cayley z)).comp z hc
  have hw : DifferentiableAt ℂ (fun w : ℂ => 2 * (1 - w)^2) z := by fun_prop
  have hf : DifferentiableAt ℂ diskProfile z := (hx.mul hw).mul hg
  exact hf.differentiableWithinAt

theorem base_hasSum {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => baseCoeff n * z^n) (diskProfile z) := by
  have hb : z ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball] using hz
  apply (Complex.hasSum_taylorSeries_on_ball base_differentiable hb).congr_fun
  intro n
  simp only [baseCoeff, sub_zero, smul_eq_mul, div_eq_mul_inv]
  ring

theorem baseCoeff_zero : baseCoeff 0 = 1 := by
  norm_num [baseCoeff, diskProfile, cayley, entireRiemannXi, Complex.Gammaℝ_one]

def shiftCoeff (c : ℕ → ℂ) (i n : ℕ) : ℂ :=
  if i ≤ n then c (n - i) else 0

theorem shift_hasSum {c : ℕ → ℂ} {z v : ℂ}
    (h : HasSum (fun n => c n * z^n) v) (i : ℕ) :
    HasSum (fun n => shiftCoeff c i n * z^n) (z^i * v) := by
  have hzero : (∑ n ∈ Finset.range i, shiftCoeff c i n * z^n) = 0 := by
    refine Finset.sum_eq_zero fun n hn => ?_
    rw [shiftCoeff, if_neg (not_le_of_gt (Finset.mem_range.mp hn)), zero_mul]
  rw [← hasSum_nat_add_iff' i, hzero, sub_zero]
  apply (h.mul_left (z^i)).congr_fun
  intro n
  simp only [shiftCoeff, if_pos (Nat.le_add_left i n), Nat.add_sub_cancel, pow_add]
  ring

theorem product_hasSum {d : ℕ} (q : Fin d → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n => (∑ i : Fin d, (q i : ℂ) * shiftCoeff baseCoeff i.val n) * z^n)
      (polynomial q z * diskProfile z) := by
  simp only [polynomial, Finset.sum_mul, mul_assoc]
  exact hasSum_sum (s := Finset.univ)
    (f := fun i : Fin d => fun n => (q i : ℂ) * (shiftCoeff baseCoeff i.val n * z^n))
    (a := fun i : Fin d => (q i : ℂ) * (z^i.val * diskProfile z))
    (fun i _ => (shift_hasSum (base_hasSum hz) i.val).mul_left (q i : ℂ))

theorem errorCoeff_formula {d : ℕ} (q : Fin d → ℝ) (n : ℕ) :
    errorCoeff q n = (if n = 0 then (1 : ℂ) else 0) -
      ∑ i : Fin d, (q i : ℂ) * shiftCoeff baseCoeff i.val n := by
  refine congrFun (coeff_unique (c := errorCoeff q)
    (d := fun m => (if m = 0 then (1 : ℂ) else 0) -
      ∑ i : Fin d, (q i : ℂ) * shiftCoeff baseCoeff i.val m)
    (f := errorFunction q) (fun _ hz => error_hasSum q hz) ?_) n
  intro z hz
  have hone : HasSum (fun m : ℕ => (if m = 0 then (1 : ℂ) else 0) * z^m) 1 := by
    apply (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun
    intro m
    by_cases hm : m = 0 <;> simp [hm]
  unfold errorFunction
  exact (hone.sub (product_hasSum q hz)).congr_fun (fun _ => sub_mul _ _ _)

end PrimeRadialHeatIsometry.PrincipalBridge

end
