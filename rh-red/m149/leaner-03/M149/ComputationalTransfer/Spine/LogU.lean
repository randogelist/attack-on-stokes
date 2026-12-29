import M149.Converse

/-!
The original U at modulus two.  Its discrete slope is the prime sum
in the class 1 mod 2.  The two-sided estimate comes from the AP PNT
already imported by M149.Converse, without the comparison theorem.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace M149.ComputationalTransfer

open Filter
open scoped Topology

/-- Sum a relative error against the exact increments of t². -/
theorem limit_of_slope_two (L Θ : ℕ → ℝ)
    (hstep : ∀ t, L (t+1) = L t + Θ t)
    (hθ : Tendsto (fun t : ℕ => Θ t / ((2*t+1 : ℕ) : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun t : ℕ => L t / (t : ℝ)^2) atTop (𝓝 1) := by
  refine Metric.tendsto_nhds.2 ?_
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.1 hθ _ hδ)
  let E (t : ℕ) := L t - (t : ℝ)^2
  have herr (t : ℕ) (ht : N ≤ t) :
      |Θ t - ((2*t+1 : ℕ) : ℝ)| ≤ ε / 2 * ((2*t+1 : ℕ) : ℝ) := by
    have hx : 0 < ((2*t+1 : ℕ) : ℝ) := by positivity
    have h : dist (Θ t / ((2*t+1 : ℕ) : ℝ)) 1 < ε / 2 := hN t ht
    rw [Real.dist_eq, div_sub_one hx.ne', abs_div, abs_of_pos hx] at h
    exact ((div_lt_iff₀ hx).mp h).le
  have hsum (t : ℕ) (ht : N ≤ t) :
      |E t| ≤ |E N| + ε / 2 * (t : ℝ)^2 := by
    induction t, ht using Nat.le_induction with
    | base => exact le_add_of_nonneg_right (by positivity)
    | succ t ht ih =>
      have hinc : E (t+1) = E t + (Θ t - ((2*t+1 : ℕ) : ℝ)) := by
        unfold E
        rw [hstep t]
        push_cast
        ring
      rw [hinc]
      refine (abs_add_le _ _).trans ((add_le_add ih (herr t ht)).trans_eq ?_)
      push_cast
      ring
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop (1 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (|E N| / (ε / 2)))]
    with t ht ht1 hcut
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht1
  have hpos : 0 < (t : ℝ) := lt_of_lt_of_le zero_lt_one ht'
  have ht2 : 0 < (t : ℝ)^2 := pow_pos hpos 2
  have hsmall : |E N| < ε / 2 * (t : ℝ)^2 := by
    calc
      |E N| < (t : ℝ) * (ε / 2) := (div_lt_iff₀ hδ).mp hcut
      _ = ε / 2 * (t : ℝ) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        rw [sq]
        exact le_mul_of_one_le_right hpos.le ht') hδ.le
  change dist (L t / (t : ℝ)^2) 1 < ε
  rw [Real.dist_eq, div_sub_one ht2.ne', abs_div, abs_of_pos ht2, div_lt_iff₀ ht2]
  change |E t| < ε * (t : ℝ)^2
  linarith only [hsum t ht, hsmall]

open Finset Asymptotics NativePrimeProbe

/-- Keep the full limit in the prime-number-theorem argument of
M149.theta_lower, before passing to the one-sided estimate. -/
private theorem progression_limit (q : ℕ) (hq : 2 ≤ q) :
    Tendsto (fun x : ℝ => classTheta q x / (x / (q.totient : ℝ)))
      atTop (𝓝 1) := by
  have hφ : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have he : (fun x : ℝ => classTheta q x) ~[atTop]
      (fun x : ℝ => x / (q.totient : ℝ)) := by
    have H := chebyshev_asymptotic_pnt (q := q) (a := 1)
      (by omega) (Nat.coprime_one_left _) (by omega)
    have heq : (fun x : ℝ => classTheta q x) =
        (fun x : ℝ => ∑ p ∈ (Iic ⌊x⌋₊).filter Nat.Prime,
          if p % q = 1 then Real.log p else 0) := by
      funext x
      have hi : Icc 0 ⌊x⌋₊ = Iic ⌊x⌋₊ := by ext; simp
      rw [classTheta, hi, sum_filter]
      apply sum_congr rfl
      intro i _
      simp only [primeWeight, Nat.mod_eq_of_lt (by omega : 1 < q), ite_and]
    rw [heq]
    exact H
  apply (isEquivalent_iff_tendsto_one ?_).mp he
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact (div_pos hx hφ).ne'

/-- Unconditional leading term for the unmodified prime product at q = 2. -/
theorem logU_two :
    Tendsto (fun t : ℕ => Real.log (M149.U 2 t : ℝ) / (t : ℝ)^2) atTop (𝓝 1) := by
  refine limit_of_slope_two (fun t => Real.log (M149.U 2 t : ℝ))
    (fun t => classTheta 2 ((2*t+1 : ℕ) : ℝ)) (fun t => M149.log_U_succ 2 t le_rfl) ?_
  have hlim : Tendsto (fun x : ℝ => classTheta 2 x / x) atTop (𝓝 1) := by
    simpa only [Nat.totient_two, Nat.cast_one, div_one] using progression_limit 2 le_rfl
  have hi : Tendsto (fun t : ℕ => 2*t+1) atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    filter_upwards [eventually_ge_atTop b] with t ht
    omega
  exact hlim.comp (tendsto_natCast_atTop_atTop.comp hi)

end M149.ComputationalTransfer
