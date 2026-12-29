import M149.ComputationalTransfer.Spine.Products
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1500000
open Filter
open scoped Topology

namespace M149.ComputationalTransfer

/-- Take the quotient in the reals. Both operands before division are positive integers. -/
noncomputable def ratio (P : ℕ → Bool) (q n : ℕ) : ℝ :=
  (M149.U q (2 * n^2) : ℝ) / (M149.U q (cap P (n * (n + q))) : ℝ)^4

/-- The value at zero is irrelevant to both limits. -/
noncomputable def signal (P : ℕ → Bool) (n : ℕ) : ℝ :=
  Real.log (ratio P 2 n) / (4 * (n : ℝ)^4)

/-- This classical bit describes the limit. The finite computation never calls it. -/
noncomputable def verdict (P : ℕ → Bool) : ℝ := by
  classical
  exact if ∀ k, P k = true then 0 else 1

theorem verdict_eq_zero (P : ℕ → Bool) : verdict P = 0 ↔ ∀ k, P k = true := by
  classical
  by_cases h : ∀ k, P k = true <;> simp [verdict, h]

theorem verdict_eq_one (P : ℕ → Bool) : verdict P = 1 ↔ ¬ ∀ k, P k = true := by
  classical
  by_cases h : ∀ k, P k = true <;> simp [verdict, h]

theorem signal_eq (P : ℕ → Bool) (n : ℕ) :
    signal P n =
      Real.log (M149.U 2 (2 * n^2) : ℝ) / ((2 * n^2 : ℕ) : ℝ)^2 -
      Real.log (M149.U 2 (cap P (n * (n + 2))) : ℝ) / (n : ℝ)^4 := by
  have hx : 0 < (M149.U 2 (2 * n^2) : ℝ) := by
    exact_mod_cast u_pos 2 (2 * n^2)
  have hy : 0 < (M149.U 2 (cap P (n * (n + 2))) : ℝ) := by
    exact_mod_cast u_pos 2 (cap P (n * (n + 2)))
  unfold signal ratio
  rw [Real.log_div hx.ne' (pow_ne_zero 4 hy.ne'), Real.log_pow]
  by_cases hn : n = 0
  · simp [hn]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  push_cast
  field_simp <;> ring

private theorem index_tends {f : ℕ → ℕ} (h : ∀ n : ℕ, n ≤ f n) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  filter_upwards [eventually_ge_atTop b] with n hn
  exact hn.trans (h n)

private theorem inv_index_tends :
    Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private theorem normalized_right_all
    (hU : Tendsto (fun t : ℕ => Real.log (M149.U 2 t : ℝ) / (t : ℝ)^2) atTop (𝓝 1))
    {P : ℕ → Bool} (h : ∀ k, P k = true) :
    Tendsto (fun n : ℕ =>
      Real.log (M149.U 2 (cap P (n * (n + 2))) : ℝ) / (n : ℝ)^4) atTop (𝓝 1) := by
  have hidx : Tendsto (fun n : ℕ => n * (n + 2)) atTop atTop :=
    index_tends (by intro n; nlinarith)
  have h₁ : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have h₂ : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
  have hscale : Tendsto (fun n : ℕ => (1 + 2 * (n : ℝ)⁻¹)^2) atTop (𝓝 1) := by
    simpa using (h₁.add (h₂.mul inv_index_tends)).pow 2
  have hprod := (hU.comp hidx).mul hscale
  rw [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  change Real.log (M149.U 2 (n * (n + 2)) : ℝ) / ((n * (n + 2) : ℕ) : ℝ)^2 *
      (1 + 2 * (n : ℝ)⁻¹)^2 =
    Real.log (M149.U 2 (cap P (n * (n + 2))) : ℝ) / (n : ℝ)^4
  rw [cap_of_all h]
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hp : (n : ℝ) + 2 ≠ 0 := by positivity
  push_cast
  field_simp <;> ring

private theorem normalized_right_fail
    {P : ℕ → Bool} (h : ¬ ∀ k, P k = true) :
    Tendsto (fun n : ℕ =>
      Real.log (M149.U 2 (cap P (n * (n + 2))) : ℝ) / (n : ℝ)^4) atTop (𝓝 0) := by
  obtain ⟨T, hT⟩ := cap_stable h
  have hc : Tendsto (fun _ : ℕ => Real.log (M149.U 2 T : ℝ)) atTop
      (𝓝 (Real.log (M149.U 2 T : ℝ))) := tendsto_const_nhds
  have hfixed : Tendsto (fun n : ℕ => Real.log (M149.U 2 T : ℝ) / (n : ℝ)^4)
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, inv_pow] using hc.mul (inv_index_tends.pow 4)
  refine hfixed.congr' ?_
  filter_upwards [eventually_ge_atTop T] with n hn
  rw [hT (n * (n + 2)) (hn.trans (by nlinarith))]

/-- The input about the uncapped prime product suffices for every Boolean stream. -/
theorem signal_limit
    (hU : Tendsto (fun t : ℕ => Real.log (M149.U 2 t : ℝ) / (t : ℝ)^2) atTop (𝓝 1))
    (P : ℕ → Bool) : Tendsto (signal P) atTop (𝓝 (verdict P)) := by
  have hidx : Tendsto (fun n : ℕ => 2 * n^2) atTop atTop :=
    index_tends (by intro n; cases n <;> nlinarith)
  have hleft : Tendsto (fun n : ℕ =>
      Real.log (M149.U 2 (2 * n^2) : ℝ) / ((2 * n^2 : ℕ) : ℝ)^2) atTop (𝓝 1) :=
    hU.comp hidx
  rw [funext (signal_eq P)]
  by_cases h : ∀ k, P k = true
  · rw [(verdict_eq_zero P).2 h]
    simpa only [sub_self] using hleft.sub (normalized_right_all hU h)
  · rw [(verdict_eq_one P).2 h]
    simpa only [sub_zero] using hleft.sub (normalized_right_fail h)

/-- This subsequence consists precisely of the admissible indices for modulus two. -/
theorem signal_even_limit
    (hU : Tendsto (fun t : ℕ => Real.log (M149.U 2 t : ℝ) / (t : ℝ)^2) atTop (𝓝 1))
    (P : ℕ → Bool) :
    Tendsto (fun n : ℕ => signal P (2 * n)) atTop (𝓝 (verdict P)) :=
  (signal_limit hU P).comp
    (index_tends (f := fun n : ℕ => 2 * n) (by intro n; omega))

theorem signal_even_zero_iff
    (hU : Tendsto (fun t : ℕ => Real.log (M149.U 2 t : ℝ) / (t : ℝ)^2) atTop (𝓝 1))
    (P : ℕ → Bool) :
    Tendsto (fun n : ℕ => signal P (2 * n)) atTop (𝓝 0) ↔ ∀ k, P k = true := by
  rw [← verdict_eq_zero P]
  constructor
  · exact fun hz => tendsto_nhds_unique (signal_even_limit hU P) hz
  · intro h
    rw [← h]
    exact signal_even_limit hU P

end M149.ComputationalTransfer
