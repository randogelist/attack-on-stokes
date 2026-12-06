import Frontdoor.NativeHausdorffUpper
import Mathlib.Data.Nat.Find

/-!
# FRONTDOOR: adjacent scales turn grid counts into interval mass bounds

The interval-grid estimate is an explicit hypothesis here. The concrete
scale limit supplies its positive lower balance, while a first-crossing
argument chooses the two neighboring cylinder scales. No measure
construction or project research axiom is used in this module.
-/

noncomputable section

open Filter
open scoped Topology

namespace NumberTheory.Frontdoor

/-- The finite-prefix grid estimate needed by the mass-distribution argument. -/
def IntervalGridBound (b : ℕ) (s : ℝ)
    (ν : MeasureTheory.Measure ℝ) : Prop :=
  ∀ n : ℕ, ∀ x y : ℝ, x ≤ y →
    ν (Set.Icc x y) ≤
      ENNReal.ofReal
        (((y - x) * (denom b n : ℝ) + 2) / (prefixCount b s n : ℝ))

/-- On the unit exponent range, the chord quotient decreases with scale. -/
theorem interval_power_slope
    (s ℓ D : ℝ) (ht : s ≤ 1) (hℓ : 0 < ℓ) (hD : 0 < D)
    (hℓD : ℓ ≤ D) :
    ℓ * D ^ s ≤ ℓ ^ s * D := by
  have hp := Real.rpow_le_rpow_of_nonpos hℓ hℓD
    (by linarith : s - 1 ≤ 0)
  simp only [Real.rpow_sub hD s 1, Real.rpow_sub hℓ s 1,
    Real.rpow_one] at hp
  have hc := (div_le_div_iff₀ hD hℓ).1 hp
  calc
    ℓ * D ^ s = D ^ s * ℓ := mul_comm _ _
    _ ≤ ℓ ^ s * D := hc

/-- A purely numerical transfer between two neighboring scales. -/
theorem adjacent_scale_grid_bound
    (s c N M q D E ℓ : ℝ)
    (hs : 0 ≤ s) (ht : s ≤ 1)
    (hc : 0 < c) (hN : 0 < N) (hM : 0 < M) (hq : 0 < q)
    (hD : 0 < D) (hE : 0 < E) (hℓ : 0 < ℓ)
    (hbal : c ≤ N * D ^ s) (hbalNext : c ≤ (N * M) * E ^ s)
    (hchild : D ≤ 4 * M / q) (hEℓ : E ≤ ℓ) (hℓD : ℓ ≤ D) :
    (ℓ * q + 2) / (N * M) ≤ (12 / c) * ℓ ^ s := by
  have hNM : 0 < N * M := mul_pos hN hM
  have hpow : 0 < ℓ ^ s := Real.rpow_pos_of_pos hℓ s
  have hcross : (ℓ * q + 2) * c ≤ (12 * ℓ ^ s) * (N * M) := by
    by_cases hsmall : ℓ * q ≤ 1
    · have hnum : ℓ * q + 2 ≤ 3 := by linarith
      have hbalℓ : c ≤ (N * M) * ℓ ^ s :=
        hbalNext.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hE.le hEℓ hs) hNM.le)
      calc
        (ℓ * q + 2) * c ≤ 3 * c :=
          mul_le_mul_of_nonneg_right hnum hc.le
        _ ≤ 3 * ((N * M) * ℓ ^ s) :=
          mul_le_mul_of_nonneg_left hbalℓ (by norm_num)
        _ ≤ 12 * ((N * M) * ℓ ^ s) :=
          mul_le_mul_of_nonneg_right (by norm_num)
            (mul_nonneg hNM.le hpow.le)
        _ = (12 * ℓ ^ s) * (N * M) := by ring
    · have hlarge : 1 ≤ ℓ * q := le_of_lt (lt_of_not_ge hsmall)
      have hnum : ℓ * q + 2 ≤ 3 * ℓ * q := by linarith
      have hslope := interval_power_slope s ℓ D ht hℓ hD hℓD
      have hDq : D * q ≤ 4 * M := (le_div_iff₀ hq).1 hchild
      calc
        (ℓ * q + 2) * c ≤ (3 * ℓ * q) * c :=
          mul_le_mul_of_nonneg_right hnum hc.le
        _ ≤ (3 * ℓ * q) * (N * D ^ s) :=
          mul_le_mul_of_nonneg_left hbal (by positivity)
        _ = (3 * N * q) * (ℓ * D ^ s) := by ring
        _ ≤ (3 * N * q) * (ℓ ^ s * D) :=
          mul_le_mul_of_nonneg_left hslope (by positivity)
        _ = (3 * N * ℓ ^ s) * (D * q) := by ring
        _ ≤ (3 * N * ℓ ^ s) * (4 * M) :=
          mul_le_mul_of_nonneg_left hDq (by positivity)
        _ = (12 * ℓ ^ s) * (N * M) := by ring
  calc
    (ℓ * q + 2) / (N * M) ≤ (12 * ℓ ^ s) / c :=
      (div_le_div_iff₀ hNM hc).2 hcross
    _ = (12 / c) * ℓ ^ s := by ring

/-- The parent cylinder is controlled by its child grid and branching count. -/
theorem coverWidth_le_child_grid
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (n : ℕ) :
    coverWidth b s n ≤
      4 * (alphabet b s n : ℝ) / (denom b (n + 1) : ℝ) := by
  have hwN : 0 < weight b s n :=
    weight_pos_of_cutoff b s n (cubic_cutoff b hb n)
  have hM : 2 ≤ alphabet b s n :=
    alphabet_ge_two_of_cutoff b s n (cubic_cutoff b hb n)
  have hfloor : ratio b n < (alphabet b s n + 1) * weight b s n := by
    exact (Nat.div_lt_iff_lt_mul hwN).1 (Nat.lt_succ_self _)
  have hbranch : alphabet b s n + 1 ≤ 2 * alphabet b s n := by omega
  have hrN : ratio b n ≤ 2 * alphabet b s n * weight b s n :=
    hfloor.le.trans (Nat.mul_le_mul_right _ hbranch)
  have hr : (ratio b n : ℝ) ≤
      2 * (alphabet b s n : ℝ) * (weight b s n : ℝ) := by
    exact_mod_cast hrN
  have hw : (0 : ℝ) < (weight b s n : ℝ) := by exact_mod_cast hwN
  have hq : (0 : ℝ) < (denom b n : ℝ) := denom_cast_positive b n
  have hQ : (0 : ℝ) < (denom b (n + 1) : ℝ) :=
    denom_cast_positive b (n + 1)
  unfold coverWidth
  apply (div_le_div_iff₀ (mul_pos hw hq) hQ).2
  calc
    2 * (denom b (n + 1) : ℝ) =
        (ratio b n : ℝ) * (2 * (denom b n : ℝ)) := by
      rw [denom_step_cast]
      ring
    _ ≤ (2 * (alphabet b s n : ℝ) * (weight b s n : ℝ)) *
        (2 * (denom b n : ℝ)) :=
      mul_le_mul_of_nonneg_right hr (by positivity)
    _ = (4 * (alphabet b s n : ℝ)) *
        ((weight b s n : ℝ) * (denom b n : ℝ)) := by ring

/-- First crossing of a positive length; monotonicity of the scales is unnecessary. -/
theorem adjacent_scale_index
    {D : ℕ → ℝ} (hD : Tendsto D atTop (nhds (0 : ℝ)))
    (N : ℕ) (ℓ : ℝ) (hℓ : 0 < ℓ) (hstart : ℓ < D N) :
    ∃ n : ℕ, N ≤ n ∧ D (n + 1) ≤ ℓ ∧ ℓ < D n := by
  classical
  have hex : ∃ k : ℕ, D (N + k) ≤ ℓ := by
    obtain ⟨K, hK⟩ := eventually_atTop.1 ((tendsto_order.1 hD).2 ℓ hℓ)
    exact ⟨K, (hK (N + K) (by omega)).le⟩
  cases hk : Nat.find hex with
  | zero =>
    have hzero := Nat.find_spec hex
    rw [hk, Nat.add_zero] at hzero
    exact False.elim (not_le_of_gt hstart hzero)
  | succ k =>
    refine ⟨N + k, by omega, ?_, ?_⟩
    · have hnext := Nat.find_spec hex
      simpa only [hk, Nat.succ_eq_add_one, Nat.add_assoc] using hnext
    · exact lt_of_not_ge (Nat.find_min hex (by omega : k < Nat.find hex))

/-- An eventual positive balance follows from the actual concrete scale limit. -/
theorem exists_eventual_scale_lower
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c ≤ (prefixCount b s n : ℝ) * coverWidth b s n ^ s := by
  let L : ℝ := Real.exp (countLogConstant b s + s * Real.log 2)
  have hL : 0 < L := (concrete_scale_product_limit b hb s hs ht).2
  have hlim : Tendsto
      (fun n : ℕ ↦ (prefixCount b s n : ℝ) * coverWidth b s n ^ s)
      atTop (nhds L) := (concrete_scale_product_limit b hb s hs ht).1
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_order.1 hlim).1 (L / 2) (by linarith))
  refine ⟨L / 2, by positivity, N, ?_⟩
  intro n hn
  exact (hN n hn).le

/-- A positive-length small interval satisfies a uniform power mass bound. -/
theorem interval_mass_le_of_scale_balance
    (b : ℕ) (hb : 2 ≤ b) (s : ℝ) (hs : 0 < s) (ht : s < 1)
    (ν : MeasureTheory.Measure ℝ) (hgrid : IntervalGridBound b s ν)
    (c : ℝ) (hc : 0 < c) (N : ℕ)
    (hbalance : ∀ n : ℕ, N ≤ n →
      c ≤ (prefixCount b s n : ℝ) * coverWidth b s n ^ s)
    (x y : ℝ) (hxy : 0 < y - x) (hsmall : y - x < coverWidth b s N) :
    ν (Set.Icc x y) ≤ ENNReal.ofReal ((12 / c) * (y - x) ^ s) := by
  obtain ⟨n, hNn, hn, hn'⟩ :=
    adjacent_scale_index (coverWidth_tendsto_zero b hb s) N (y - x) hxy hsmall
  have hMNat : 0 < alphabet b s n :=
    (by decide : (0 : ℕ) < 2).trans_le
      (alphabet_ge_two_of_cutoff b s n (cubic_cutoff b hb n))
  have hM : (0 : ℝ) < (alphabet b s n : ℝ) := by exact_mod_cast hMNat
  have hnext : c ≤
      ((prefixCount b s n : ℝ) * (alphabet b s n : ℝ)) *
        coverWidth b s (n + 1) ^ s := by
    simpa only [prefixCount_cast_step] using hbalance (n + 1) (by omega)
  have hbound := adjacent_scale_grid_bound s c
    (prefixCount b s n : ℝ) (alphabet b s n : ℝ)
    (denom b (n + 1) : ℝ) (coverWidth b s n)
    (coverWidth b s (n + 1)) (y - x)
    hs.le ht.le hc (prefixCount_cast_positive b hb s n) hM
    (denom_cast_positive b (n + 1)) (coverWidth_positive b hb s n)
    (coverWidth_positive b hb s (n + 1)) hxy
    (hbalance n hNn) hnext (coverWidth_le_child_grid b hb s n) hn hn'.le
  have hreal : ((y - x) * (denom b (n + 1) : ℝ) + 2) /
      (prefixCount b s (n + 1) : ℝ) ≤ (12 / c) * (y - x) ^ s := by
    simpa only [prefixCount_cast_step] using hbound
  exact (hgrid (n + 1) x y (by linarith)).trans
    (ENNReal.ofReal_le_ofReal hreal)

end NumberTheory.Frontdoor
