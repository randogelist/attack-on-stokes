import OddZeta.Uniform10r3.Spine.Poles

/-! Termwise differentiation of the partial fraction identity on the half-line
to the right of M. Coefficients remain rational and the two symmetry
cancellations survive every derivative. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

/-- At stage h the pole order is s-h. The final exponent s is fixed throughout. -/
def RawExpansion (r t h : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ (S P : Finset ℕ) (b : ℕ → ℕ → ℚ), Indices r ⊆ S ∧
    (∀ s ∈ S, 1 < s ∧ h < s) ∧ (∀ s ∈ S, s ∉ Indices r → ∑ p ∈ P, b s p = 0) ∧
    ∀ x : ℝ, (M t : ℝ) < x → f x =
      ∑ s ∈ S, ∑ p ∈ P, (b s p : ℝ) / (x - (M t : ℝ) + (p : ℝ)) ^ (s - h)

theorem one_pole (a x c : ℝ) (n : ℕ) (hn : 0 < n) (hx : x + a ≠ 0) :
    HasDerivAt (fun y : ℝ => c / (y + a) ^ n)
      (-(n : ℝ) * c / (x + a) ^ (n + 1)) x := by
  have hm : HasDerivAt (fun y : ℝ => y + a) 1 x := (hasDerivAt_id' x).add_const a
  have h := (hasDerivAt_const x c).fun_div (hm.fun_pow n) (pow_ne_zero n hx)
  apply h.congr_deriv
  simp only [zero_mul, zero_sub, mul_one]
  rw [div_eq_div_iff (pow_ne_zero _ (pow_ne_zero _ hx)) (pow_ne_zero _ hx)]
  have he : (x + a) ^ (n - 1) * (x + a) ^ (n + 1) = ((x + a) ^ n) ^ 2 := by
    rw [← pow_add, ← pow_mul, show n - 1 + (n + 1) = n * 2 by omega]
  linear_combination -(c * (n : ℝ)) * he

theorem raw_step {r t h : ℕ} {f : ℝ → ℝ} (H : RawExpansion r t (h + 1) f) :
    RawExpansion r t h (deriv f) := by
  obtain ⟨S, P, b, sub, hs, van, he⟩ := H
  let c : ℕ → ℕ → ℚ := fun s p => -((s - (h + 1) : ℕ) : ℚ) * b s p
  refine ⟨S, P, c, sub, fun s hS => ⟨(hs s hS).1, by have := (hs s hS).2; omega⟩, ?_, ?_⟩
  · intro s hS hn
    simp only [c, ← Finset.mul_sum, van s hS hn, mul_zero]
  · intro x hx
    have hd : HasDerivAt
        (fun y : ℝ => ∑ s ∈ S, ∑ p ∈ P,
          (b s p : ℝ) / (y - (M t : ℝ) + (p : ℝ)) ^ (s - (h + 1)))
        (∑ s ∈ S, ∑ p ∈ P, (c s p : ℝ) / (x - (M t : ℝ) + (p : ℝ)) ^ (s - h)) x := by
      refine HasDerivAt.fun_sum fun s hS => HasDerivAt.fun_sum fun p _ => ?_
      have hs' := (hs s hS).2
      have hxp : x + (-(M t : ℝ) + (p : ℝ)) ≠ 0 := by
        have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
        linarith
      have hq := one_pole (-(M t : ℝ) + (p : ℝ)) x (b s p : ℝ)
        (s - (h + 1)) (by omega) hxp
      simpa only [c, Rat.cast_mul, Rat.cast_neg, Rat.cast_natCast, sub_eq_add_neg,
        add_assoc, show s - (h + 1) + 1 = s - h by omega] using hq
    have hf : HasDerivAt f
        (∑ s ∈ S, ∑ p ∈ P, (c s p : ℝ) / (x - (M t : ℝ) + (p : ℝ)) ^ (s - h)) x :=
      hd.congr_of_eventuallyEq ((eventually_gt_nhds hx).mono fun y hy => he y hy)
    exact hf.deriv

theorem raw_iterate {r t h : ℕ} {f : ℝ → ℝ} (H : RawExpansion r t h f) :
    RawExpansion r t 0 (iteratedDeriv h f) := by
  induction h generalizing f with
  | zero => rwa [iteratedDeriv_zero]
  | succ h ih =>
    rw [iteratedDeriv_succ']
    exact ih (raw_step H)

theorem poles_of_raw {r t e : ℕ}
    (H : RawExpansion r t (r - 1) (fun x => weight r t x * (x ^ 2) ^ e)) :
    PoleIdentity r t e := by
  obtain ⟨S, P, b, sub, hs, van, he⟩ := raw_iterate H
  refine ⟨S, P, fun s p => b s p / (Nat.factorial (r - 1) : ℚ),
    sub, fun s hS => (hs s hS).1, ?_, ?_⟩
  · intro s hS hn
    rw [← Finset.sum_div, van s hS hn, zero_div]
  · intro m
    have hx : (M t : ℝ) < ((M t + 1 + m : ℕ) : ℝ) := by
      exact_mod_cast (show M t < M t + 1 + m by omega)
    rw [he _ hx, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold reciprocal
    have hw : ((M t + 1 + m : ℕ) : ℝ) - M t + p = ((m + p : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    rw [hw, Nat.sub_zero, Rat.cast_div, Rat.cast_natCast, div_right_comm]
    ring

end UniformOddZeta
