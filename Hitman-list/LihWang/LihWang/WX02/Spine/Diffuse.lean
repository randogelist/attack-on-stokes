import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar implications of §§40 and 45 of the Lih–Wang argument.
The estimate at the interpolation point and the endpoint estimate are explicit
inputs. The results here also give the arithmetic connecting (100) to (98).
-/

namespace LihWang.WX02

/-- The upper bound on the right of (G15), with the order cast to ℝ. -/
noncomputable def diffuseCost (V κ γ b n : ℝ) : ℝ :=
  V / 8 + (1885 / 100000) * κ + (36 / 100) * γ + 2 * b / n

private theorem diffuse_exp_tangent (x y : ℝ) :
    (y - x + 1) * Real.exp x ≤ Real.exp y := by
  calc
    _ ≤ Real.exp (y - x) * Real.exp x :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add, sub_add_cancel]

/-- At each interpolation point the logarithmic upper bound is sufficient
when the lower endpoint estimate covers the midpoint threshold. -/
theorem diffuse_chord {p p₁ t U E : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2)
    (hp : p ≤ Real.exp (2 * t * U)) (he : Real.exp E ≤ p₁)
    (hgate : 2 * Real.exp U - 1 ≤ Real.exp E) :
    p ≤ 1 - t + t * p₁ := by
  have hw : 0 ≤ 1 - 2 * t := by linarith only [ht']
  have hv : 0 ≤ 2 * t := by linarith only [ht]
  let x := 2 * t * U
  calc
    p ≤ Real.exp x := hp
    _ = (1 - 2 * t) * ((0 - x + 1) * Real.exp x) +
        (2 * t) * ((U - x + 1) * Real.exp x) := by
      dsimp [x]
      ring
    _ ≤ (1 - 2 * t) * Real.exp 0 + (2 * t) * Real.exp U :=
      add_le_add
        (mul_le_mul_of_nonneg_left (diffuse_exp_tangent x 0) hw)
        (mul_le_mul_of_nonneg_left (diffuse_exp_tangent x U) hv)
    _ = 1 - t + t * (2 * Real.exp U - 1) := by rw [Real.exp_zero]; ring
    _ ≤ 1 - t + t * p₁ :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (hgate.trans he) ht)

/-- Convert (98) to its exponential form. -/
theorem diffuse_gate_of_log {U E : ℝ}
    (h : Real.log (2 * Real.exp U - 1) ≤ E) :
    2 * Real.exp U - 1 ≤ Real.exp E := by
  by_cases hpos : 0 < 2 * Real.exp U - 1
  · exact (Real.exp_log hpos).symm.le.trans (Real.exp_le_exp.mpr h)
  · exact (le_of_not_gt hpos).trans (Real.exp_pos _).le

/-- The logarithmic upper estimate at a positive interpolation parameter. -/
theorem diffuse_exp_upper {p t U : ℝ} (ht : 0 < t)
    (hp : Real.log p / (2 * t) ≤ U) : p ≤ Real.exp (2 * t * U) := by
  by_cases hpos : 0 < p
  · have hden : 0 < 2 * t := by linarith only [ht]
    have hlog : Real.log p ≤ 2 * t * U := by
      rw [mul_comm (2 * t) U]
      exact (div_le_iff₀ hden).mp hp
    exact (Real.exp_log hpos).symm.le.trans (Real.exp_le_exp.mpr hlog)
  · exact (le_of_not_gt hpos).trans (Real.exp_pos _).le

/-- Combine (G15), the lower estimate of §43, and the log gate (98). -/
theorem diffuse_chord_of_log {p p₁ t U E : ℝ} (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hp : Real.log p / (2 * t) ≤ U) (he : E ≤ Real.log p₁) (hp₁ : 0 < p₁)
    (hgate : Real.log (2 * Real.exp U - 1) ≤ E) :
    p ≤ 1 - t + t * p₁ := by
  exact diffuse_chord ht.le ht' (diffuse_exp_upper ht hp)
    ((Real.exp_le_exp.mpr he).trans (Real.exp_log hp₁).le)
    (diffuse_gate_of_log hgate)

/-- The variance target (100) implies the lower bound on the expression (94). -/
theorem diffuse_energy_of_variance {ι : Type*} (s : Finset ι) (c w : ι → ℝ)
    {V L : ℝ} (hc : ∀ i ∈ s, 1 / 2 ≤ c i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpay : (68 / 100) * V ≤ 2 * L + ∑ i ∈ s, w i) :
    (34 / 100) * V ≤ L + ∑ i ∈ s, c i * w i := by
  have hsum : (1 / 2 : ℝ) * (∑ i ∈ s, w i) ≤ ∑ i ∈ s, c i * w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hc i hi) (hw i hi))
  linarith only [hpay, hsum]

/-- The rational comparison in §45.2. The order hypothesis is multiplied
through by V so the scalar statement also handles V = 0. -/
theorem diffuse_double_cost_le {V κ γ b n : ℝ}
    (hV : 0 ≤ V) (hκ : κ ≤ V) (hγ : γ ≤ V / 20) (hn : 0 < n)
    (hsize : 250 * b ≤ n * V) :
    2 * diffuseCost V κ γ b n ≤ (34 / 100) * V := by
  have hbn : 2 * b / n ≤ (8 / 1000) * V := by
    apply (div_le_iff₀ hn).mpr
    nlinarith only [hsize]
  unfold diffuseCost
  linarith only [hV, hκ, hγ, hbn]

/-- An elementary sufficient estimate for the exponential gate. -/
theorem diffuse_gate_of_double_le {U E : ℝ} (h : 2 * U ≤ E) :
    2 * Real.exp U - 1 ≤ Real.exp E := by
  calc
    _ ≤ Real.exp U * Real.exp U := by nlinarith only [sq_nonneg (Real.exp U - 1)]
    _ = Real.exp (2 * U) := by rw [two_mul, Real.exp_add]
    _ ≤ Real.exp E := Real.exp_le_exp.mpr h

/-- Transfer the sufficient energy bound of §45.2 to the exponential gate. -/
theorem diffuse_gate_of_energy {V κ γ b n E : ℝ}
    (hV : 0 ≤ V) (hκ : κ ≤ V) (hγ : γ ≤ V / 20) (hn : 0 < n)
    (hsize : 250 * b ≤ n * V) (hE : (34 / 100) * V ≤ E) :
    2 * Real.exp (diffuseCost V κ γ b n) - 1 ≤ Real.exp E :=
  diffuse_gate_of_double_le ((diffuse_double_cost_le hV hκ hγ hn hsize).trans hE)

/-- In the nonnegative cost regime this is exactly the logarithmic gate (98). -/
theorem diffuse_log_gate_of_energy {V κ γ b n E : ℝ}
    (hV : 0 ≤ V) (hκ : κ ≤ V) (hγ : γ ≤ V / 20) (hn : 0 < n)
    (hsize : 250 * b ≤ n * V) (hE : (34 / 100) * V ≤ E)
    (hcost : 0 ≤ diffuseCost V κ γ b n) :
    Real.log (2 * Real.exp (diffuseCost V κ γ b n) - 1) ≤ E := by
  have hge : 1 ≤ Real.exp (diffuseCost V κ γ b n) := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr hcost
  have hpos : 0 < 2 * Real.exp (diffuseCost V κ γ b n) - 1 := by
    linarith only [hge]
  apply Real.exp_le_exp.mp
  rw [Real.exp_log hpos]
  exact diffuse_gate_of_energy hV hκ hγ hn hsize hE

/-- A set of retained stages with the discrepancy bound of §45.2
and sufficient total squared variation pays for (100). -/
theorem diffuse_variance_of_stages {ι : Type*} (s : Finset ι) (w T θ D : ι → ℝ)
    {V L : ℝ} (hL : 0 ≤ L) (hT : ∀ i ∈ s, 0 ≤ T i)
    (hdisc : ∀ i ∈ s, θ i + D i ≤ 15 / 100)
    (hw : ∀ i ∈ s, (1 - θ i - D i) * T i ≤ w i)
    (hvariation : (8 / 10) * V ≤ ∑ i ∈ s, T i) :
    (68 / 100) * V ≤ 2 * L + ∑ i ∈ s, w i := by
  have hsum : (85 / 100 : ℝ) * (∑ i ∈ s, T i) ≤ ∑ i ∈ s, w i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hcoef : (85 / 100 : ℝ) ≤ 1 - θ i - D i := by
      linarith only [hdisc i hi]
    exact (mul_le_mul_of_nonneg_right hcoef (hT i hi)).trans (hw i hi)
  linarith only [hL, hvariation, hsum]

/-- The sufficient stage condition (100) yields the full scalar implication
once the two permanent bounds are supplied. -/
theorem diffuse_chord_of_variance {ι : Type*} (s : Finset ι) (c w : ι → ℝ)
    {p p₁ t V κ γ b n L : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1 / 2)
    (hp : Real.log p / (2 * t) ≤ diffuseCost V κ γ b n)
    (he : L + (∑ i ∈ s, c i * w i) ≤ Real.log p₁) (hp₁ : 0 < p₁)
    (hV : 0 ≤ V) (hκ : κ ≤ V) (hγ : γ ≤ V / 20)
    (hn : 0 < n) (hsize : 250 * b ≤ n * V)
    (hc : ∀ i ∈ s, 1 / 2 ≤ c i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hpay : (68 / 100) * V ≤ 2 * L + ∑ i ∈ s, w i) :
    p ≤ 1 - t + t * p₁ := by
  have hE := diffuse_energy_of_variance s c w hc hw hpay
  exact diffuse_chord ht.le ht' (diffuse_exp_upper ht hp)
    ((Real.exp_le_exp.mpr he).trans (Real.exp_log hp₁).le)
    (diffuse_gate_of_energy hV hκ hγ hn hsize hE)

end LihWang.WX02
