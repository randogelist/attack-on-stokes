import CollatzDeltaOne.AveragedPrefixes.Spine.RouteArithmetic
import CollatzDeltaOne.AveragedPrefixes.Spine.Arithmetic

/-! The original r5 terminal proof, isolated from the interval route.
The data count terminal indices, so equal terminal values are permitted. -/
namespace CollatzDeltaOne.AveragedPrefixes.Route
noncomputable section
open Finset Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 100000

structure Visits (shell : ℕ → ℝ) where
  indices : Finset ℕ
  terminal : ℕ → ℕ
  weight : ℕ → ℕ → ℝ
  terminal_pos : ∀ i ∈ indices, 0 < terminal i
  reciprocal : terminalFloor ≤ ∑ i ∈ indices, 1 / (terminal i : ℝ)
  fixed_payment : ∀ i ∈ indices, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    perTerminal * (1 / (terminal i : ℝ)) - ε ≤ weight i n
  disjoint : ∀ᶠ n : ℕ in atTop, ∑ i ∈ indices, weight i n ≤ shell n

/-- Only finitely many indices are fixed before the lower limit is used. -/
private theorem aggregate (s : Finset ℕ) (u : ℕ → ℝ) (w : ℕ → ℕ → ℝ)
    (pay : ∀ i ∈ s, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, u i - ε ≤ w i n)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∑ i ∈ s, u i) - ε ≤ ∑ i ∈ s, w i n := by
  induction s using Finset.induction_on generalizing ε with
  | empty => exact Eventually.of_forall fun _ => by simp [he.le]
  | @insert i s hi ih =>
    have hp : ∀ j ∈ s, ∀ a : ℝ, 0 < a → ∀ᶠ n : ℕ in atTop, u j - a ≤ w j n :=
      fun j hj => pay j (mem_insert_of_mem hj)
    filter_upwards [pay i (mem_insert_self i s) _ (half_pos he),
      ih hp _ (half_pos he)] with n ha hb
    rw [sum_insert hi, sum_insert hi]
    linarith

theorem terminal_payment {shell : ℕ → ℝ} (v : Visits shell)
    {L : ℝ} (hl : Tendsto shell atTop (𝓝 L)) :
    perTerminal * terminalFloor ≤ L := by
  have hc := mul_le_mul_of_nonneg_left v.reciprocal per_nonneg
  rw [Finset.mul_sum] at hc
  by_contra! h
  let ε := (perTerminal * terminalFloor - L)/2
  have he : 0 < ε := half_pos (sub_pos.mpr h)
  have he' := aggregate v.indices (fun i => perTerminal * (1 / (v.terminal i : ℝ)))
    v.weight v.fixed_payment ε he
  have ht := hl.eventually (gt_mem_nhds (show L < L+ε by linarith))
  obtain ⟨n, ⟨hp,hd⟩,hu⟩ := ((he'.and v.disjoint).and ht).exists
  change shell n < L + ε at hu
  unfold ε at hp hu
  linarith only [hc,hp,hd,hu]

private theorem transfer {shell : ℕ → ℝ} (v : Visits shell) {r ℓ : ℝ}
    (hr : 0 ≤ r) (hb : ℓ ≤ logQuarter)
    (hh : Tendsto shell atTop (𝓝 (r*ℓ))) :
    printed < r := by
  have h := r5_payment.trans_le (terminal_payment v hh)
  exact lt_of_mul_lt_mul_right (h.trans_le (mul_le_mul_of_nonneg_left hb hr)) quarter_pos.le

/-- In the centered conversion ℓ is the logarithmic shell width divided by four. -/
theorem centered_floor {shell : ℕ → ℝ} (v : Visits shell) {δ ℓ : ℝ}
    (hd : 0 ≤ δ) (hb : ℓ ≤ logQuarter)
    (hh : Tendsto shell atTop (𝓝 (δ*ℓ))) :
    (5684690861546113563420720 : ℝ)/10^14243 < δ ∧ (1 : ℝ)/2^47232 < δ := by
  have h := transfer v hd hb hh
  rw [printed_eq] at h
  exact ⟨h, r5_binary_lt_decimal.trans h⟩

/-- The ordinary conversion uses the same quarter-width and twice the mass. -/
theorem ordinary_floor {shell : ℕ → ℝ} (v : Visits shell) {δ ℓ : ℝ}
    (hd : 0 ≤ δ) (hb : ℓ ≤ logQuarter)
    (hh : Tendsto shell atTop (𝓝 ((2*δ)*ℓ))) :
    (2842345430773056781710360 : ℝ)/10^14243 < δ ∧ (1 : ℝ)/2^47233 < δ := by
  have h := transfer v (show 0 ≤ 2*δ by positivity) hb hh
  rw [printed_eq] at h
  have h' := r5_binary_lt_decimal.trans h
  constructor
  · have eq : (5684690861546113563420720 : ℝ)/10^14243 =
        2 * (2842345430773056781710360 / 10^14243) := by
      rw [← mul_div_assoc]
      exact congrArg (fun x : ℝ => x / 10^14243) (by norm_num)
    rw [eq] at h
    exact lt_of_mul_lt_mul_left h (by norm_num)
  · rw [show (47233 : ℕ) = 47232 + 1 by decide, pow_succ, ← div_div]
    exact (div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (h'.trans_eq (mul_comm _ _))

end
end CollatzDeltaOne.AveragedPrefixes.Route
