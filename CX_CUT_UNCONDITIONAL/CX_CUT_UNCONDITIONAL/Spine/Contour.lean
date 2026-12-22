import UniversalRows

/-! The Laguerre coefficient from contour integration by parts.
The inverse Möbius coordinate is T = (1-z)/z. -/
set_option autoImplicit false
noncomputable section
namespace CutConstruction
open CubicMoment Metric Finset
open scoped Real

abbrev rad7 : ℝ := 6 / 7
def fullTurn : ℂ := 2 * (Real.pi : ℂ) * Complex.I
def czExp (L : ℝ) (z : ℂ) : ℂ := Complex.exp (-(13 * (L : ℂ)) * (z / (1 - z)))
def czBase (L : ℝ) (k : ℕ) (z : ℂ) : ℂ := czExp L z / z^k / (1-z)^2
private def czTerm (L : ℝ) (i : ℕ) (z : ℂ) : ℂ :=
  ((1-z)/z)^i * czExp L z / (1-z)^2

theorem radial_nonzero (z : ℂ) (hz : z ∈ sphere (0 : ℂ) rad7) : z ≠ 0 := by
  intro h
  norm_num [h, mem_sphere, rad7] at hz

theorem radial_denom (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) rad7) : 1 - z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h] at hz
  norm_num [mem_closedBall, rad7] at hz

theorem czExp_deriv (L : ℝ) (z : ℂ) (h : 1-z ≠ 0) :
    HasDerivAt (czExp L) (czExp L z * (-(13 * (L : ℂ)) / (1-z)^2)) z := by
  have hd : HasDerivAt (fun w : ℂ => w / (1-w)) (1 / (1-z)^2) z := by
    have d := (hasDerivAt_id' z).fun_div ((hasDerivAt_id' z).const_sub 1) h
    convert d using 1
    ring
  unfold czExp
  have d := (hd.const_mul (-(13 * (L : ℂ)))).cexp
  convert d using 1
  ring

theorem contour_integrable (f : ℂ → ℂ)
    (hf : ∀ z : ℂ, z ≠ 0 → 1 - z ≠ 0 → ContinuousAt f z) :
    CircleIntegrable f 0 rad7 := by
  apply ContinuousOn.circleIntegrable (by norm_num [rad7] : 0 ≤ rad7)
  intro z hz
  exact (hf z (radial_nonzero z hz) (radial_denom z (sphere_subset_closedBall hz))).continuousWithinAt

private theorem eta_zero (L : ℝ) : (∮ z in C(0, rad7), czTerm L 0 z) = 0 := by
  have hf : DifferentiableOn ℂ (fun z : ℂ => czExp L z / (1-z)^2) (closedBall 0 rad7) := by
    intro z hz
    have hn := radial_denom z hz
    exact ((czExp_deriv L z hn).differentiableAt.div
      (show DifferentiableAt ℂ (fun w : ℂ => (1-w)^2) z by fun_prop)
      (pow_ne_zero _ hn)).differentiableWithinAt
  simp only [czTerm, pow_zero, one_mul]
  exact (hf.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero
    (by norm_num [rad7])

private theorem eta_one (L : ℝ) : (∮ z in C(0, rad7), czTerm L 1 z) = fullTurn := by
  have hf : DifferentiableOn ℂ (fun z : ℂ => czExp L z / (1-z)) (closedBall 0 rad7) := by
    intro z hz
    have hn := radial_denom z hz
    exact ((czExp_deriv L z hn).differentiableAt.div
      (show DifferentiableAt ℂ (fun w : ℂ => 1-w) z by fun_prop) hn).differentiableWithinAt
  have hc := hf.circleIntegral_sub_inv_smul (show (0 : ℂ) ∈ ball (0 : ℂ) rad7 from
    mem_ball_self (by norm_num [rad7]))
  calc
    _ = ∮ z in C(0, rad7), (z - 0)⁻¹ • (czExp L z / (1-z)) := by
      apply circleIntegral.integral_congr (by norm_num [rad7])
      intro z hz
      have h := radial_denom z (sphere_subset_closedBall hz)
      have hn := radial_nonzero z hz
      simp only [czTerm, pow_one, sub_zero, smul_eq_mul]
      field_simp <;> ring
    _ = _ := by simpa [czExp, fullTurn, smul_eq_mul] using hc

private theorem eta_integrable (L : ℝ) (j : ℕ) (c : ℂ) :
    CircleIntegrable (fun z => c * czTerm L j z) 0 rad7 := by
  apply contour_integrable
  intro z hz hn
  have he := (czExp_deriv L z hn).continuousAt
  unfold czTerm
  fun_prop (disch := first | assumption | positivity)

private theorem eta_rec (L : ℝ) (i : ℕ) :
    ((i+1 : ℕ) : ℂ) * (∮ z in C(0, rad7), czTerm L (i+2) z) =
      (-(13 * (L : ℂ))) * (∮ z in C(0, rad7), czTerm L (i+1) z) := by
  have he : (∮ z in C(0, rad7),
      (-(13 * (L : ℂ))) * czTerm L (i+1) z - ((i+1 : ℕ) : ℂ) * czTerm L (i+2) z) = 0 := by
    apply circleIntegral.integral_eq_zero_of_hasDerivWithinAt
      (f := fun z : ℂ => ((1-z)/z)^(i+1) * czExp L z) (by norm_num [rad7])
    intro z hz
    have hn := radial_denom z (sphere_subset_closedBall hz)
    have h := radial_nonzero z hz
    have ht : HasDerivAt (fun w : ℂ => (1-w)/w) (-1 / z^2) z := by
      have d := ((hasDerivAt_id' z).const_sub 1).fun_div (hasDerivAt_id' z) h
      convert d using 1
      ring
    apply HasDerivAt.hasDerivWithinAt
    convert! (ht.pow (i+1)).mul (czExp_deriv L z hn) using 1
    simp only [czTerm, Nat.add_sub_cancel, pow_succ]
    field_simp <;> ring
  rw [circleIntegral.integral_sub (eta_integrable L _ _) (eta_integrable L _ _),
    circleIntegral.integral_const_mul, circleIntegral.integral_const_mul] at he
  exact (sub_eq_zero.mp he).symm

private theorem eta_eval (L : ℝ) (i : ℕ) :
    (∮ z in C(0, rad7), czTerm L (i+1) z) =
      fullTurn * ((-(13 * (L : ℂ)))^i / (i.factorial : ℂ)) := by
  induction i with
  | zero => simpa using eta_one L
  | succ i ih =>
    have e := eta_rec L i
    rw [ih] at e
    have hn : ((i+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    apply mul_left_cancel₀ hn
    rw [e, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    have hf : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    field_simp <;> ring

theorem contour_lag (L : ℝ) (k : ℕ) :
    (∮ z in C(0, rad7), czBase L k z) = fullTurn * (lag k (13*L) : ℂ) := by
  let f := fun (i : ℕ) (z : ℂ) => (k.choose i : ℂ) * czTerm L i z
  have hf (i : ℕ) (_ : i ∈ range (k+1)) : CircleIntegrable (f i) 0 rad7 :=
    eta_integrable L i _
  calc
    _ = ∮ z in C(0, rad7), ∑ i ∈ range (k+1), f i z := by
      apply circleIntegral.integral_congr (by norm_num [rad7])
      intro z hz
      have hn := radial_nonzero z hz
      have h : (1-z)/z + 1 = z⁻¹ := by field_simp <;> ring
      have hp := congrArg (fun w : ℂ => w^k) h
      simp only [add_pow, one_pow, mul_one, inv_pow] at hp
      unfold f czTerm czBase
      rw [div_eq_mul_inv (czExp L z), ← hp, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl ?_
      intro i _
      ring
    _ = ∑ i ∈ range (k+1), (k.choose i : ℂ) * (∮ z in C(0, rad7), czTerm L i z) := by
      rw [circleIntegral.integral_fun_sum hf]
      simp only [f, circleIntegral.integral_const_mul]
    _ = _ := by
      rw [Finset.sum_range_succ', eta_zero, mul_zero, add_zero, lag]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [eta_eval]
      ring

end CutConstruction
end
