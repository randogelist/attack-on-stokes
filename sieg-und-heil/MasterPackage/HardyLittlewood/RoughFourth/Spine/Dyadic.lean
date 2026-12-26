import Mathlib

/-!
# Passing between a dyadic increment and its prefix

Monotonicity is used only to interpolate between adjacent even arguments.
The estimates allow an arbitrary value at zero and a real limiting slope.
-/

set_option autoImplicit false
open Filter Topology
open scoped BigOperators

namespace MasterPackage.HardyLittlewood.RoughFourth

private theorem dyadic_round (S : ℝ) (a b : ℕ) (hab : a ≤ b) (hba : b ≤ a + 1) :
    S * (b : ℝ) ≤ S * (a : ℝ) + |S| := by
  have h : b = a ∨ b = a + 1 := by omega
  rcases h with rfl | rfl
  · exact le_add_of_nonneg_right (abs_nonneg S)
  · push_cast
    linarith [le_abs_self S]

private theorem dyadic_prefix_bound (F : ℕ → ℝ) (S ε : ℝ)
    (hm : Monotone F) (hε : 0 < ε) (N : ℕ)
    (hstep : ∀ k : ℕ, N ≤ k →
      |F (2 * k) - F k - S * (k : ℝ)| ≤ ε / 4 * (k : ℝ) ∧
      |S| + ε ≤ ε / 4 * (k : ℝ)) :
    ∃ C : ℝ, ∀ n : ℕ, |F n - S * (n : ℝ)| ≤ C + ε / 2 * (n : ℝ) := by
  let C := ∑ i ∈ Finset.range (2 * N + 2), |F i - S * (i : ℝ)|
  refine ⟨C, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 2 * N + 2
    · have hC : |F n - S * (n : ℝ)| ≤ C :=
        Finset.single_le_sum (f := fun i : ℕ => |F i - S * (i : ℝ)|)
          (fun i _ => abs_nonneg _) (Finset.mem_range.mpr hsmall)
      exact hC.trans (le_add_of_nonneg_right (by positivity))
    let l := n / 2
    let u := (n + 1) / 2
    have hlN : N ≤ l := by dsimp [l]; omega
    have huN : N ≤ u := by dsimp [u]; omega
    have hln : l < n := by dsimp [l]; omega
    have hun : u < n := by dsimp [u]; omega
    have hl : 2 * l ≤ n := by dsimp [l]; omega
    have hl' : n ≤ 2 * l + 1 := by dsimp [l]; omega
    have hu : n ≤ 2 * u := by dsimp [u]; omega
    have hu' : 2 * u ≤ n + 1 := by dsimp [u]; omega
    have hrl := dyadic_round S (2 * l) n hl hl'
    have hru := dyadic_round S n (2 * u) hu hu'
    push_cast at hrl hru
    have hεl := mul_le_mul_of_nonneg_left
      (show 2 * (l : ℝ) ≤ (n : ℝ) by exact_mod_cast hl) hε.le
    have hεu := mul_le_mul_of_nonneg_left
      (show 2 * (u : ℝ) ≤ (n : ℝ) + 1 by exact_mod_cast hu') hε.le
    obtain ⟨hdl, hsl⟩ := hstep l hlN
    obtain ⟨hdu, hsu⟩ := hstep u huN
    apply abs_le.mpr
    constructor
    · linarith only [(abs_le.mp (ih l hln)).1, (abs_le.mp hdl).1,
        hm hl, hrl, hεl, hsl, hε]
    · linarith only [(abs_le.mp (ih u hun)).2, (abs_le.mp hdu).2,
        hm hu, hru, hεu, hsu, hε]

/-- A nondecreasing real prefix has slope S exactly when its increments
on all integer intervals (n, 2n] have slope S. -/
theorem dyadic_iff_prefix (F : ℕ → ℝ) (S : ℝ) (hm : Monotone F) :
    Tendsto (fun n : ℕ => (F (2 * n) - F n) / (n : ℝ)) atTop (𝓝 S) ↔
      Tendsto (fun n : ℕ => F n / (n : ℝ)) atTop (𝓝 S) := by
  constructor
  · intro h
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hquarter : 0 < ε / 4 := by positivity
    have hhalf : 0 < ε / 2 := by positivity
    obtain ⟨K, hK⟩ := exists_nat_gt ((|S| + ε) / (ε / 4))
    have hstep : ∀ᶠ k : ℕ in atTop,
        |F (2 * k) - F k - S * (k : ℝ)| ≤ ε / 4 * (k : ℝ) ∧
        |S| + ε ≤ ε / 4 * (k : ℝ) := by
      filter_upwards [Metric.tendsto_nhds.1 h (ε / 4) hquarter,
        eventually_ge_atTop K, eventually_ge_atTop (1 : ℕ)] with k hk hkK hk1
      have hkpos : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      rw [Real.dist_eq] at hk
      constructor
      · have he : F (2 * k) - F k - S * (k : ℝ) =
            ((F (2 * k) - F k) / (k : ℝ) - S) * (k : ℝ) := by
          rw [sub_mul, div_mul_cancel₀ _ hkpos.ne']
        rw [he, abs_mul, abs_of_pos hkpos]
        exact mul_le_mul_of_nonneg_right hk.le hkpos.le
      · have hs : (|S| + ε) / (ε / 4) < (k : ℝ) :=
          hK.trans_le (by exact_mod_cast hkK)
        linarith only [(div_lt_iff₀ hquarter).1 hs]
    obtain ⟨N, hN⟩ := eventually_atTop.1 hstep
    obtain ⟨C, hC⟩ := dyadic_prefix_bound F S ε hm hε N hN
    obtain ⟨M, hM⟩ := exists_nat_gt (C / (ε / 2))
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (1 : ℕ)] with n hnM hn1
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hc : C / (ε / 2) < (n : ℝ) := hM.trans_le (by exact_mod_cast hnM)
    have he : F n / (n : ℝ) - S = (F n - S * (n : ℝ)) / (n : ℝ) := by
      field_simp [hnpos.ne'] <;> ring
    rw [Real.dist_eq, he, abs_div, abs_of_pos hnpos]
    apply (div_lt_iff₀ hnpos).2
    linarith only [hC n, (div_lt_iff₀ hhalf).1 hc]
  · intro h
    have hd : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
      apply tendsto_atTop.2
      intro N
      filter_upwards [eventually_ge_atTop N] with n hn
      omega
    have ht : Tendsto (fun n : ℕ => F (2 * n) / ((2 * n : ℕ) : ℝ)) atTop (𝓝 S) :=
      h.comp hd
    have hback := (ht.add ht).sub h
    rw [show S + S - S = S by ring] at hback
    apply hback.congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    change F (2 * n) / ((2 * n : ℕ) : ℝ) + F (2 * n) / ((2 * n : ℕ) : ℝ) -
        F n / (n : ℝ) = (F (2 * n) - F n) / (n : ℝ)
    push_cast
    field_simp [hnpos.ne'] <;> ring

end MasterPackage.HardyLittlewood.RoughFourth
