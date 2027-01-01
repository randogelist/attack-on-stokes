/- Adapted from Level.Descent.Base.RivalGain by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Base.RivalContact
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Accumulated relative gain of all competing arrivals on a nonrepeating path. -/

@[expose] public section

open Finset CollatzPosDens.Level.FixedTime

namespace CollatzLocal.Rival

noncomputable def gain (z d : ℕ) : ℝ := 3 ^ oddCount z d / 2 ^ d

variable {a i j z w d : ℕ}

theorem gain_pos (z d : ℕ) : 0 < gain z d := by
  unfold gain
  positivity

theorem gain_le (z d : ℕ) : gain z d * z ≤ (tmap^[d] z : ℝ) := by
  unfold gain
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_comm (tmap^[d] z : ℝ)]
  exact_mod_cast (bounds z d).1

theorem state_pos (ha : 0 < a) (i : ℕ) : 0 < tmap^[i] a := by
  induction i with
  | zero => exact ha
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have step : ∀ v : ℕ, 0 < v → 0 < tmap v := by
      intro v hv
      unfold tmap
      split <;> omega
    exact step _ ih

/-- A competing path. At positive dates a nonempty path must use a different final edge. -/
structure Alternative (a i z d : ℕ) : Prop where
  pos : 0 < z
  got : tmap^[d] z = tmap^[i] a
  edge : 0 < d → 0 < i → tmap^[d - 1] z ≠ tmap^[i - 1] a

theorem Alternative.contact (x : Ray a) (h : Alternative a i z d) :
    Meets a i z d := by
  refine ⟨h.pos, h.got, ?_⟩
  intro u hu j hj
  have e : d - u + j = i := by
    apply x
    change tmap^[d - u + j] a = tmap^[i] a
    rw [Function.iterate_add_apply, ← hj, ← Function.iterate_add_apply,
        Nat.sub_add_cancel hu.le, h.got]
  apply h.edge (by omega) (by omega)
  conv => lhs; rw [show d - 1 = d - 1 - u + u by omega]
  rw [Function.iterate_add_apply, hj, ← Function.iterate_add_apply,
      show d - 1 - u + j = i - 1 by omega]

private theorem price_step {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) * tmap n ≤ (3 : ℝ) ^ (n % 2) * n * Real.exp (1 / (n : ℝ) / 3) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have e := Real.add_one_le_exp (1 / (n : ℝ) / 3)
  have h := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (3 : ℝ) ^ (n % 2) * n)
  refine le_trans ?_ h
  rcases Nat.mod_two_eq_zero_or_one n with h0|h1
  · have hs : 2 * tmap n = n := by simp [tmap, h0]; omega
    have ht : (2 : ℝ) * tmap n = n := by exact_mod_cast hs
    rw [ht, h0, pow_zero, one_mul]
    field_simp
    linarith
  · have hs : 2 * tmap n = 3 * n + 1 := by simp [tmap, h1]; omega
    have ht : (2 : ℝ) * tmap n = 3 * n + 1 := by exact_mod_cast hs
    rw [ht, h1, pow_one]
    apply le_of_eq
    field_simp
    ring

private theorem product_bound (ha : 0 < a) (i : ℕ) :
    (tmap^[i] a : ℝ) ≤ gain a i * a *
      Real.exp ((∑ k ∈ range i, 1 / (tmap^[k] a : ℝ)) / 3) := by
  induction i with
  | zero => simp [gain, oddCount]
  | succ i ih =>
    rw [sum_range_succ, add_div, Real.exp_add, Function.iterate_succ_apply']
    have he : gain a (i + 1) = gain a i * (3 : ℝ) ^ (tmap^[i] a % 2) / 2 := by
      unfold gain
      rw [oddCount, pow_add, pow_succ]
      ring
    rw [he]
    refine (show (tmap (tmap^[i] a) : ℝ) ≤
      ((3 : ℝ) ^ (tmap^[i] a % 2) * tmap^[i] a * Real.exp (1 / (tmap^[i] a : ℝ) / 3)) / 2
      from by linarith [price_step (state_pos ha i)]).trans ?_
    calc
      _ ≤ ((3 : ℝ) ^ (tmap^[i] a % 2) * (gain a i * a *
          Real.exp ((∑ k ∈ range i, 1 / (tmap^[k] a : ℝ)) / 3)) *
          Real.exp (1 / (tmap^[i] a : ℝ) / 3)) / 2 := by gcongr
      _ = _ := by ring

theorem amplitude (ha : 0 < a) (x : Ray a) (i : ℕ) :
    (tmap^[i] a : ℝ) ≤ gain a i * a * Real.exp 5320 := by
  have hs := contacts x (range i) (fun j => tmap^[j] a) (fun _ => 0)
    (fun j _ => ⟨state_pos ha j, rfl, by simp⟩)
  apply (product_bound ha i).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (gain_pos _ _).le (Nat.cast_nonneg _))
  apply Real.exp_le_exp.mpr
  linarith

theorem compare (ha : 0 < a) (x : Ray a) (h : Alternative a i z d) :
    gain z d / gain a i ≤ 1 / (z : ℝ) * (a * Real.exp 5320) := by
  have hn : 0 < (z : ℝ) := by exact_mod_cast h.pos
  have hg := gain_pos a i
  have he := gain_le z d
  rw [h.got] at he
  have hz := he.trans (amplitude ha x i)
  field_simp
  linarith

/-- Uniform over all finite sets of dates and all choices of alternative paths. -/
theorem rivals (ha : 0 < a) (x : Ray a) (I : Finset ℕ) (z d : ℕ → ℕ)
    (h : ∀ i ∈ I, Alternative a i (z i) (d i)) :
    ∑ i ∈ I, gain (z i) (d i) / gain a i ≤ 15960 * (a * Real.exp 5320) := by
  calc
    _ ≤ ∑ i ∈ I, 1 / (z i : ℝ) * (a * Real.exp 5320) :=
      sum_le_sum fun i hi => compare ha x (h i hi)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (contacts x I z d
        (fun i hi => (h i hi).contact x)) (by positivity)

theorem late_sources (x : Ray a) (B : ℕ) :
    ∃ K : ℕ, ∀ i ≥ K, ∀ z d : ℕ, Alternative a i z d → B ≤ z := by
  induction B with
  | zero => exact ⟨0, fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨k, hk⟩ := ih
    by_cases h : ∃ i d, Alternative a i B d
    · obtain ⟨j, e, he⟩ := h
      refine ⟨max k (j + 1), ?_⟩
      intro i hi z d hd
      have hl := hk i (by omega) z d hd
      have hne : z ≠ B := by
        intro hz
        subst z
        have hij := (hd.contact x).unique x (he.contact x)
        omega
      omega
    · refine ⟨k, ?_⟩
      intro i hi z d hd
      have hl := hk i hi z d hd
      have hne : z ≠ B := by
        intro hz
        subst z
        exact h ⟨i, d, hd⟩
      omega

/-- Every competing last step loses an arbitrarily large factor, uniformly in
the competing source and duration, sufficiently far along an escaping ray. -/
theorem winning (ha : 0 < a) (x : Ray a) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ i ≥ K, ∀ z d : ℕ, Alternative a i z d → gain z d < ε * gain a i := by
  obtain ⟨B, hb⟩ := exists_nat_gt (a * Real.exp 5320 / ε)
  obtain ⟨k, hk⟩ := late_sources x B
  refine ⟨k, ?_⟩
  intro i hi z d hd
  have hz : B ≤ z := hk i hi z d hd
  have hz' : 0 < (z : ℝ) := by exact_mod_cast hd.pos
  have hlt : a * Real.exp 5320 / ε < (z : ℝ) :=
    lt_of_lt_of_le hb (by exact_mod_cast hz)
  rw [← div_lt_iff₀ (gain_pos _ _)]
  apply lt_of_le_of_lt (compare ha x hd)
  rw [one_div, inv_mul_lt_iff₀ hz']
  exact (div_lt_iff₀ hε).mp hlt

end CollatzLocal.Rival
