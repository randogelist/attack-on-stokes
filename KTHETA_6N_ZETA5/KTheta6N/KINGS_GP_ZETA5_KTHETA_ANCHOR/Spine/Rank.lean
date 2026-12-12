import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
BX28, the passage from exterior products to individual ranks.

Indices are zero based. The coordinate `i` represents rank `i+1` in
(54)–(55a). The analytic limits and the preceding spectral identities are
hypotheses. Each relation involving a rank holds eventually for that fixed
rank, so arbitrary padding of the finite arrays at early orders is harmless.
-/

open Filter Topology

namespace KThetaAnchor.Rank

noncomputable section

def size (n : ℕ) : ℝ := 8 * (n : ℝ)

def scale (i n : ℕ) : ℝ := size n ^ i * Real.sqrt (size n)

def polarity (i n : ℕ) : ℝ := (-1 : ℝ) ^ (3 * n - 3 + i)

/-- The scaled product of the largest j absolute eigenvalues of Y. -/
def exterior (y : ℕ → ℕ → ℝ) (j n : ℕ) : ℝ :=
  Real.sqrt (size n) ^ (j * j) * ∏ i ∈ Finset.range j, |y i n|

/-- The monic Gaussian squared norm at degree i. -/
def gaussian (V : ℝ) (i : ℕ) : ℝ :=
  (i.factorial : ℝ) / (Real.sqrt (2 * Real.pi * V) * V ^ i)

def volume (V : ℝ) (G : ℕ → ℝ) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range j, gaussian V i) * G j

/-- U is γ₀² and T is the common ratio of successive squared jet norms.
The input G is the limiting dual Gram determinant. -/
structure Inputs where
  β : ℝ
  κ : ℝ
  E : ℝ
  V : ℝ
  U : ℝ
  T : ℝ
  E_pos : 0 < E
  V_pos : 0 < V
  U_pos : 0 < U
  T_pos : 0 < T
  G : ℕ → ℝ
  G_pos : ∀ i, 0 < G i
  jet : ∀ i, G (i + 1) = G i * (U * T ^ i)
  y : ℕ → ℕ → ℝ
  prod_limit : ∀ j, Tendsto (exterior y j) atTop (𝓝 (volume V G j))
  pref : ℕ → ℝ
  pref_limit : Tendsto (fun n : ℕ => pref n / Real.exp (κ * n)) atTop (𝓝 E)
  eig : ℕ → ℕ → ℝ
  rescale : ∀ i, ∀ᶠ n in atTop, |eig i n| = pref n * |y i n|
  orientation : ∀ i, ∀ᶠ n in atTop, 0 < polarity i n * eig i n
  root : ℕ → ℕ → ℝ
  reciprocal : ∀ i, ∀ᶠ n in atTop, root i n = β - 1 / eig i n

variable (a : Inputs)

def amplitude (i : ℕ) : ℝ :=
  a.E * (gaussian a.V i * (a.U * a.T ^ i))

def distanceConst (i : ℕ) : ℝ := (amplitude a i)⁻¹

def spacing : ℝ := a.V / a.T

theorem gaussian_pos {V : ℝ} (hV : 0 < V) (i : ℕ) : 0 < gaussian V i := by
  apply div_pos
  · exact Nat.cast_pos.mpr (Nat.factorial_pos i)
  · exact mul_pos (Real.sqrt_pos.2 (mul_pos (mul_pos (by positivity) Real.pi_pos) hV))
      (pow_pos hV i)

theorem volume_pos (j : ℕ) : 0 < volume a.V a.G j := by
  exact mul_pos (Finset.prod_pos fun i _ => gaussian_pos a.V_pos i) (a.G_pos j)

theorem amplitude_pos (i : ℕ) : 0 < amplitude a i := by
  exact mul_pos a.E_pos (mul_pos (gaussian_pos a.V_pos i)
    (mul_pos a.U_pos (pow_pos a.T_pos i)))

theorem distanceConst_pos (i : ℕ) : 0 < distanceConst a i :=
  inv_pos.mpr (amplitude_pos a i)

theorem exterior_step (y : ℕ → ℕ → ℝ) (i n : ℕ) :
    exterior y (i+1) n = exterior y i n * (scale i n * |y i n|) := by
  have hn : 0 ≤ size n := by unfold size; positivity
  unfold exterior scale
  rw [Finset.prod_range_succ, show (i+1)*(i+1) = i*i + (2*i+1) by ring,
      pow_add, pow_succ (Real.sqrt (size n)) (2*i), pow_mul (Real.sqrt (size n)) 2 i,
      Real.sq_sqrt hn]
  ring

theorem volume_step (i : ℕ) :
    volume a.V a.G (i+1) = volume a.V a.G i * (gaussian a.V i * (a.U * a.T ^ i)) := by
  unfold volume
  rw [Finset.prod_range_succ, a.jet]
  ring

/-- Dividing consecutive product limits needs eventual, not global,
nonvanishing of the lower exterior power. -/
theorem individual_limit (i : ℕ) :
    Tendsto (fun n => scale i n * |a.y i n|) atTop
      (𝓝 (gaussian a.V i * (a.U * a.T ^ i))) := by
  have hp := volume_pos a i
  have ht := (a.prod_limit (i+1)).div (a.prod_limit i) hp.ne'
  rw [volume_step a i, mul_div_cancel_left₀ _ hp.ne'] at ht
  apply ht.congr'
  filter_upwards [(tendsto_order.1 (a.prod_limit i)).1 0 hp] with n hn
  change exterior a.y (i+1) n / exterior a.y i n = _
  rw [exterior_step, mul_div_cancel_left₀ _ hn.ne']

theorem absolute_limit (i : ℕ) :
    Tendsto (fun n => scale i n * |a.eig i n| / Real.exp (a.κ * n)) atTop
      (𝓝 (amplitude a i)) := by
  apply (a.pref_limit.mul (individual_limit a i)).congr'
  filter_upwards [a.rescale i] with n hn
  change a.pref n / Real.exp (a.κ * n) * (scale i n * |a.y i n|) = _
  rw [hn]
  ring

/-- (54), with the alternating sign moved to the left. -/
theorem signed_limit (i : ℕ) :
    Tendsto (fun n => scale i n * (polarity i n * a.eig i n) / Real.exp (a.κ * n))
      atTop (𝓝 (amplitude a i)) := by
  apply (absolute_limit a i).congr'
  filter_upwards [a.orientation i] with n hn
  have hs : polarity i n * a.eig i n = |a.eig i n| := by
    calc
      _ = |polarity i n * a.eig i n| := (abs_of_pos hn).symm
      _ = _ := by simp [abs_mul, polarity, abs_pow]
  rw [hs]

/-- (55), after multiplication by the reciprocal asymptotic scale. -/
theorem distance_limit (i : ℕ) :
    Tendsto (fun n => |a.root i n - a.β| * Real.exp (a.κ * n) / scale i n)
      atTop (𝓝 (distanceConst a i)) := by
  apply ((absolute_limit a i).inv₀ (amplitude_pos a i).ne').congr'
  filter_upwards [a.reciprocal i] with n hn
  change (scale i n * |a.eig i n| / Real.exp (a.κ * n))⁻¹ = _
  have hsub : a.root i n - a.β = -(a.eig i n)⁻¹ := by
    rw [hn, one_div]
    ring
  rw [hsub, abs_neg, abs_inv, inv_div]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

/-- Closed factorial expression for the constants in (55a). -/
theorem factorial_constant (i : ℕ) :
    distanceConst a i = distanceConst a 0 * spacing a ^ i / (i.factorial : ℝ) := by
  unfold distanceConst amplitude gaussian spacing
  simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, one_div, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

theorem constant_step (i : ℕ) :
    distanceConst a (i+1) = distanceConst a i * (spacing a / ((i : ℝ)+1)) := by
  rw [factorial_constant a (i+1), factorial_constant a i,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ac_rfl

theorem scale_step (i n : ℕ) : scale (i+1) n = size n * scale i n := by
  unfold scale
  rw [pow_succ]
  ring

/-- The ratio of two adjacent radii, divided by N, converges to R/(i+1).
This conclusion is pointwise in the rank. -/
theorem adjacent_limit (i : ℕ) :
    Tendsto (fun n => (|a.root (i+1) n - a.β| / |a.root i n - a.β|) / size n)
      atTop (𝓝 (spacing a / ((i : ℝ)+1))) := by
  have hp := distanceConst_pos a i
  have ht := (distance_limit a (i+1)).div (distance_limit a i) hp.ne'
  rw [constant_step a i, mul_div_cancel_left₀ _ hp.ne'] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hN : 0 < size n := by unfold size; positivity
  have hs : 0 < scale i n := mul_pos (pow_pos hN i) (Real.sqrt_pos.2 hN)
  change (|a.root (i+1) n - a.β| * Real.exp (a.κ * n) / scale (i+1) n) /
    (|a.root i n - a.β| * Real.exp (a.κ * n) / scale i n) = _
  rw [scale_step, div_div_div_comm, mul_div_mul_right _ _ (Real.exp_pos _).ne',
      mul_div_cancel_right₀ _ hs.ne']

/-- Normalization for the two central roots, in the form used by BX29. -/
def edgeScale (n : ℕ) : ℝ := Real.sqrt (size n) / Real.exp (a.κ * n)

theorem edgeScale_pos : ∀ᶠ n in atTop, 0 < edgeScale a n := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  unfold edgeScale size
  positivity

theorem edgeScale_ratio :
    Tendsto (fun n => edgeScale a (n+1) / edgeScale a n) atTop
      (𝓝 (Real.exp (-a.κ))) := by
  have hN : Tendsto (fun n : ℕ => size (n+1) / size n) atTop (𝓝 1) := by
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have ht := hc.add tendsto_inv_atTop_nhds_zero_nat
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    unfold size
    rw [Nat.cast_add, Nat.cast_one]
    field_simp <;> ring
  have hs := hN.sqrt.mul_const (Real.exp (-a.κ))
  rw [Real.sqrt_one, one_mul] at hs
  apply hs.congr'
  filter_upwards with n
  change Real.sqrt (size (n+1) / size n) * Real.exp (-a.κ) = _
  have hn : 0 ≤ size (n+1) := by unfold size; positivity
  have he : a.κ * ((n+1 : ℕ) : ℝ) - a.κ * (n : ℝ) = a.κ := by
    rw [Nat.cast_add, Nat.cast_one]
    ring
  unfold edgeScale
  rw [div_div_div_comm, ← Real.exp_sub, he, Real.exp_neg, Real.sqrt_div hn]
  <;> exact (div_eq_mul_inv _ _).symm

theorem edge_near :
    Tendsto (fun n => |a.root 0 n - a.β| / edgeScale a n) atTop (𝓝 (distanceConst a 0)) := by
  apply (distance_limit a 0).congr'
  filter_upwards with n
  simp only [scale, edgeScale, pow_zero, one_mul, div_eq_mul_inv, mul_inv_rev, inv_inv]
  ac_rfl

theorem edge_far :
    Tendsto (fun n => |a.root 1 n - a.β| / ((n : ℝ) * edgeScale a n)) atTop
      (𝓝 (8 * distanceConst a 1)) := by
  apply ((distance_limit a 1).const_mul 8).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  unfold scale edgeScale size
  rw [pow_one]
  field_simp <;> ring

/-- The fixed-rank conclusions of BX28 from the analytic inputs above. -/
theorem BX28 (i : ℕ) :
    Tendsto (fun n => scale i n * (polarity i n * a.eig i n) / Real.exp (a.κ * n))
        atTop (𝓝 (amplitude a i)) ∧
    Tendsto (fun n => |a.root i n - a.β| * Real.exp (a.κ * n) / scale i n)
        atTop (𝓝 (distanceConst a 0 * spacing a ^ i / (i.factorial : ℝ))) ∧
    Tendsto (fun n => (|a.root (i+1) n - a.β| / |a.root i n - a.β|) / size n)
        atTop (𝓝 (spacing a / ((i : ℝ)+1))) := by
  rw [← factorial_constant a i]
  exact ⟨signed_limit a i, distance_limit a i, adjacent_limit a i⟩

end
end KThetaAnchor.Rank
