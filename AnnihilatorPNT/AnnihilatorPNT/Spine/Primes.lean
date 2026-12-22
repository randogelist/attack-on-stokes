import AnnihilatorPNT.Spine.Residues
import AnnihilatorPNT.Spine.Transfer

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory
open scoped Topology Classical

namespace AnnihilatorPNT

inductive Family where
  | primes
  | roots

/-- Odd prime outside the image of the least prime divisor map on odd primes. -/
def IsPrimeRoot (q : ℕ) : Prop :=
  Nat.Prime q ∧ 3 ≤ q ∧
    ¬ ∃ p : ℕ, Nat.Prime p ∧ 3 ≤ p ∧ Nat.minFac (2 ^ p - 1) = q

def primeWeight (n : ℕ) : ℝ := if Nat.Prime n then Real.log n else 0

def weight : Family → ℕ → ℝ
  | .primes => primeWeight
  | .roots => fun n => if IsPrimeRoot n then primeWeight n else 0

def removed (s : Family) (n : ℕ) : ℝ := primeWeight n - weight s n

/-- For roots this is precisely the sieve input on the excluded logarithmic mass. -/
def Thin (s : Family) : Prop :=
  Tendsto (fun x : ℝ => stair (removed s) x / x) atTop (𝓝 0)

theorem thin_primes : Thin .primes := by
  simpa [Thin, stair, removed, weight] using
    (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) atTop (𝓝 0))

def Mass : Prop := Tendsto (fun x : ℝ => stair primeWeight x / x) atTop (𝓝 1)

/-- Linear irrational phases only. This log-weighted version includes the constant test. -/
def LinearEquidistribution : Prop :=
  ∀ α : ℝ, Irrational α → ∀ f : ℝ → ℝ, Continuous f → (∀ t, f (t + 1) = f t) →
    Tendsto (fun x : ℝ => stair (fun n => primeWeight n * f ((n : ℝ) * α)) x / x)
      atTop (𝓝 (∫ t in (0 : ℝ)..1, f t))

theorem mass_of_linear (h : LinearEquidistribution) : Mass := by
  simpa [Mass, intervalIntegral.integral_const] using
    h (Real.sqrt 2) irrational_sqrt_two (fun _ => 1) continuous_const (fun _ => rfl)

def Phase (Z : ℕ → ℝ) (α : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (n : ℝ) * (Z n - α)) atTop (𝓝 0)

def W (s : Family) (Z : ℕ → ℝ) : ℝ → ℝ :=
  stair (fun n => weight s n * bernoulli ((n : ℝ) * Z n))

def Slope (s : Family) (Z : ℕ → ℝ) (c : ℝ) : Prop :=
  Tendsto (fun x : ℝ => W s Z x / x) atTop (𝓝 c)

def Response (s : Family) (Z : ℕ → ℝ) (v : ℝ) : Prop :=
  Tendsto (cutoff (W s Z)) atTop (𝓝 v)

theorem response_of_slope {s : Family} {Z : ℕ → ℝ} {c : ℝ} (h : Slope s Z c) :
    Response s Z (2 * Real.log 2 * c) :=
  cutoff_limit (W s Z)
    (stair_integrable (fun n => weight s n * bernoulli ((n : ℝ) * Z n))) h

theorem primeWeight_nonneg (n : ℕ) : 0 ≤ primeWeight n := by
  by_cases hn : Nat.Prime n
  · rw [primeWeight, if_pos hn]
    exact Real.log_nonneg (by exact_mod_cast hn.one_lt.le)
  · simp [primeWeight, hn]

theorem removed_nonneg (s : Family) (n : ℕ) : 0 ≤ removed s n := by
  cases s with
  | primes => simp [removed, weight]
  | roots =>
    by_cases h : IsPrimeRoot n <;> simp [removed, weight, h, primeWeight_nonneg]

private theorem delete_thin {s : Family} (hs : Thin s) (Z : ℕ → ℝ) :
    Tendsto (fun x : ℝ => (W .primes Z x - W s Z x) / x) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [eventually_gt_atTop (0 : ℝ), Metric.tendsto_nhds.mp hs ε hε]
    with x hx hεx
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hx] at hεx ⊢
  apply lt_of_le_of_lt _ hεx
  apply div_le_div_of_nonneg_right _ hx.le
  refine le_trans ?_ (le_abs_self _)
  unfold W stair
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro n _
  change |primeWeight n * bernoulli ((n : ℝ) * Z n) -
    weight s n * bernoulli ((n : ℝ) * Z n)| ≤ removed s n
  rw [← sub_mul, abs_mul]
  change |removed s n| * _ ≤ _
  rw [abs_of_nonneg (removed_nonneg s n)]
  exact mul_le_of_le_one_right (removed_nonneg s n) (bernoulli_bound _)

/-- Moving the phase and discarding the exceptional primes both preserve the slope. -/
theorem move_phase {s : Family} {Z : ℕ → ℝ} {α c : ℝ}
    (hm : Mass) (hs : Thin s) (hZ : Phase Z α)
    (hc : Slope .primes (fun _ => α) c) : Slope s Z c := by
  let e (n : ℕ) := bernoulli ((n : ℝ) * Z n) - bernoulli ((n : ℝ) * α)
  have he : Tendsto e atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hZ ε hε] with n hn
    rw [Real.dist_eq, sub_zero, mul_sub] at hn
    rw [Real.dist_eq, sub_zero]
    exact (bernoulli_lipschitz _ _).trans_lt hn
  have ht := transfer_small primeWeight_nonneg hm he
  have hadd : Slope .primes Z c := by
    have H := Filter.Tendsto.add hc ht
    rw [add_zero] at H
    refine H.congr' (Eventually.of_forall fun x => ?_)
    simp only [W, weight, stair, e, mul_sub, Finset.sum_sub_distrib]
    <;> ring
  have H := Filter.Tendsto.sub hadd (delete_thin hs Z)
  rw [sub_zero] at H
  refine H.congr' (Eventually.of_forall fun x => ?_)
  simp only [← sub_div, sub_sub_cancel]

end AnnihilatorPNT

end
