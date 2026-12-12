import OddZeta.Uniform10r3.Spine.InnerPoles
import OddZeta.Uniform10r3.Spine.Reflection

/-! Reflection and normalized derivatives at the inner endpoint. Keeping the
actual coefficients permits subsequent valuation bounds on each pole. -/
noncomputable section
namespace UniformOddZeta
open Filter Topology

theorem inner_reflect_sum {V : Type*} [AddCommMonoid V] (t : ℕ) (b : ℕ → V) :
    ∑ p ∈ innerField t, b (2 * poleEnd t - p) = ∑ p ∈ innerField t, b p := by
  simpa only [innerField, Nat.add_sub_cancel] using
    Finset.sum_range_reflect b (2 * poleEnd t + 1)

def innerSymmCoeff (t n : ℕ) (b : ℕ → ℚ) (p : ℕ) : ℚ :=
  (b p - (-1) ^ n * b (2 * poleEnd t - p)) / 2

theorem inner_symm_total (t n : ℕ) (b : ℕ → ℚ) :
    ∑ p ∈ innerField t, innerSymmCoeff t n b p =
      (1 - (-1 : ℚ) ^ n) * (∑ p ∈ innerField t, b p) / 2 := by
  unfold innerSymmCoeff
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, inner_reflect_sum]
  ring

theorem inner_symm_row (t n : ℕ) (b : ℕ → ℚ) (x : ℝ) :
    innerRow t n (innerSymmCoeff t n b) x = (innerRow t n b x - innerRow t n b (-x)) / 2 := by
  have href : innerRow t n b (-x) =
      ∑ p ∈ innerField t, (b (2 * poleEnd t - p) : ℝ) /
         (-x - (poleEnd t : ℝ) + ((2 * poleEnd t - p : ℕ) : ℝ)) ^ n :=
    (inner_reflect_sum t (fun p => (b p : ℝ) / (-x - (poleEnd t : ℝ) + (p : ℝ)) ^ n)).symm
  rw [href]
  unfold innerRow
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpt : p ≤ 2 * poleEnd t := Nat.le_of_lt_succ (Finset.mem_range.mp hp)
  have he : -x - (poleEnd t : ℝ) + ((2 * poleEnd t - p : ℕ) : ℝ) =
      -(x - (poleEnd t : ℝ) + (p : ℝ)) := by
    rw [Nat.cast_sub hpt]
    push_cast
    ring
  rw [he]
  unfold innerSymmCoeff
  push_cast
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_pow, hn.neg_pow, one_pow]
    ring
  · rw [hn.neg_pow, hn.neg_pow, one_pow, div_neg]
    ring

def derivFactor (s h : ℕ) : ℚ := (-1 : ℚ) ^ h * ((s - 1).choose h : ℚ)

def innerDerived (r t : ℕ) (b : ℕ → ℕ → ℚ) (s p : ℕ) : ℚ :=
  derivFactor s (r - 1) * innerSymmCoeff t (s - (r - 1)) (b s) p

def InnerIdentity (r t e : ℕ) (c : ℕ → ℕ → ℚ) : Prop :=
  Indices r ⊆ Finset.Icc r (cutoff r - 1) ∧
  (∀ s ∈ Finset.Icc r (cutoff r - 1), 1 < s) ∧
  (∀ s ∈ Finset.Icc r (cutoff r - 1), s ∉ Indices r → ∑ p ∈ innerField t, c s p = 0) ∧
  ∀ m : ℕ, iteratedDeriv (r - 1) (fun x : ℝ => weight r t x * (x ^ 2) ^ e)
    (↑(poleEnd t + 1 + m) : ℝ) / (Nat.factorial (r - 1) : ℝ) =
    ∑ s ∈ Finset.Icc r (cutoff r - 1), ∑ p ∈ innerField t,
      (c s p : ℝ) * reciprocal s (m + p)

private theorem inner_step_coefficient (s h : ℕ) (b : ℚ) :
    derivFactor s h * (-((s - (h + 1) : ℕ) : ℚ) * b) * (h.factorial : ℚ) =
      derivFactor s (h + 1) * b * ((h + 1).factorial : ℚ) := by
  have hn := Nat.choose_succ_right_eq (s - 1) h
  rw [show s - 1 - h = s - (h + 1) by omega] at hn
  have hq : ((s - 1).choose (h + 1) : ℚ) * ((h + 1 : ℕ) : ℚ) =
      ((s - 1).choose h : ℚ) * ((s - (h + 1) : ℕ) : ℚ) := by exact_mod_cast hn
  unfold derivFactor
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
  linear_combination ((-1 : ℚ) ^ h * b * (h.factorial : ℚ)) * hq

private theorem inner_first_deriv (S P : Finset ℕ) (a h : ℕ)
    (f : ℝ → ℝ) (b : ℕ → ℕ → ℚ) (hs : ∀ s ∈ S, h + 1 < s)
    (he : ∀ x : ℝ, (a : ℝ) < x → f x =
      ∑ s ∈ S, ∑ p ∈ P, (b s p : ℝ) / (x - (a : ℝ) + (p : ℝ)) ^ (s - (h + 1)))
    (x : ℝ) (hx : (a : ℝ) < x) :
    deriv f x = ∑ s ∈ S, ∑ p ∈ P,
      ((-((s - (h + 1) : ℕ) : ℚ) * b s p : ℚ) : ℝ) /
        (x - (a : ℝ) + (p : ℝ)) ^ (s - h) := by
  let c : ℕ → ℕ → ℚ := fun s p => -((s - (h + 1) : ℕ) : ℚ) * b s p
  have hd : HasDerivAt
      (fun y : ℝ => ∑ s ∈ S, ∑ p ∈ P,
        (b s p : ℝ) / (y - (a : ℝ) + (p : ℝ)) ^ (s - (h + 1)))
      (∑ s ∈ S, ∑ p ∈ P, (c s p : ℝ) / (x - (a : ℝ) + (p : ℝ)) ^ (s - h)) x := by
    refine HasDerivAt.fun_sum fun s hS => HasDerivAt.fun_sum fun p _ => ?_
    have hs' := hs s hS
    have hxp : x + (-(a : ℝ) + (p : ℝ)) ≠ 0 := by
      have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      linarith
    have hq := one_pole (-(a : ℝ) + (p : ℝ)) x (b s p : ℝ)
      (s - (h + 1)) (by omega) hxp
    simpa only [c, Rat.cast_mul, Rat.cast_neg, Rat.cast_natCast, sub_eq_add_neg,
      add_assoc, show s - (h + 1) + 1 = s - h by omega] using hq
  have hf : HasDerivAt f
      (∑ s ∈ S, ∑ p ∈ P, (c s p : ℝ) / (x - (a : ℝ) + (p : ℝ)) ^ (s - h)) x :=
    hd.congr_of_eventuallyEq ((eventually_gt_nhds hx).mono fun y hy => he y hy)
  exact hf.deriv

theorem inner_derivatives (S P : Finset ℕ) (a h : ℕ)
    (f : ℝ → ℝ) (b : ℕ → ℕ → ℚ) (hs : ∀ s ∈ S, h < s)
    (he : ∀ x : ℝ, (a : ℝ) < x → f x =
      ∑ s ∈ S, ∑ p ∈ P, (b s p : ℝ) / (x - (a : ℝ) + (p : ℝ)) ^ (s - h))
    (x : ℝ) (hx : (a : ℝ) < x) :
    iteratedDeriv h f x = ∑ s ∈ S, ∑ p ∈ P,
      ((derivFactor s h * b s p * (h.factorial : ℚ) : ℚ) : ℝ) /
        (x - (a : ℝ) + (p : ℝ)) ^ s := by
  induction h generalizing f b with
  | zero =>
    rw [iteratedDeriv_zero]
    simpa [derivFactor] using he x hx
  | succ h ih =>
    let c : ℕ → ℕ → ℚ := fun s p => -((s - (h + 1) : ℕ) : ℚ) * b s p
    have hh : ∀ s ∈ S, h < s := fun s hS => lt_trans (Nat.lt_succ_self h) (hs s hS)
    rw [iteratedDeriv_succ', ih (deriv f) c hh (inner_first_deriv S P a h f b hs he)]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
    unfold c
    rw [inner_step_coefficient]

theorem inner_identity (r t e : ℕ) (hr : Odd r) (h3 : 3 ≤ r) (b : ℕ → ℕ → ℚ)
    (hb : (∑ p ∈ innerField t, b r p) = 0)
    (he : ∀ x : ℝ, (poleEnd t : ℝ) < |x| →
      weight r t x * (x ^ 2) ^ e =
      ∑ s ∈ Finset.Icc r (cutoff r - 1), innerRow t (s - (r - 1)) (b s) x) :
    InnerIdentity r t e (innerDerived r t b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    unfold Indices at hs
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro s hs
    have := (Finset.mem_Icc.mp hs).1
    omega
  · intro s hs hn
    unfold innerDerived
    rw [← Finset.mul_sum, inner_symm_total]
    by_cases hsr : s = r
    · subst s
      rw [hb]
      ring
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hs
    have hEven : Even (s - (r - 1)) := by
      obtain ⟨a, ha⟩ := hr
      obtain ⟨c, hc⟩ := (cutoff_spec r ⟨a, ha⟩ h3).1
      rcases Nat.even_or_odd s with hv | ho
      · obtain ⟨u, h⟩ := hv
        exact ⟨u - a, by omega⟩
      · exfalso
        apply hn
        obtain ⟨u, h⟩ := ho
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨u,h⟩⟩
    rw [hEven.neg_pow, one_pow, sub_self, zero_mul, zero_div, mul_zero]
  · intro m
    let B : ℕ → ℕ → ℚ := fun s => innerSymmCoeff t (s - (r - 1)) (b s)
    have hB (x : ℝ) (hx : (poleEnd t : ℝ) < x) :
        weight r t x * (x ^ 2) ^ e =
        ∑ s ∈ Finset.Icc r (cutoff r - 1), innerRow t (s - (r - 1)) (B s) x := by
      have hx' : (poleEnd t : ℝ) < |x| := hx.trans_le (le_abs_self _)
      unfold B
      simp_rw [inner_symm_row]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← he x hx', ← he (-x) (by rwa [abs_neg]),
        weight_reflect r t hr h3, neg_sq]
      ring
    have hs : ∀ s ∈ Finset.Icc r (cutoff r - 1), r - 1 < s := by
      intro s h
      have := (Finset.mem_Icc.mp h).1
      omega
    have hx : (poleEnd t : ℝ) < ((poleEnd t + 1 + m : ℕ) : ℝ) := by
      exact_mod_cast (show poleEnd t < poleEnd t + 1 + m by omega)
    rw [inner_derivatives _ (innerField t) (poleEnd t) (r - 1)
      (fun x : ℝ => weight r t x * (x ^ 2) ^ e) B hs hB _ hx, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hw : ((poleEnd t + 1 + m : ℕ) : ℝ) - poleEnd t + p = ((m + p : ℕ) : ℝ) + 1 := by
      push_cast
      ring
    have hn : (Nat.factorial (r - 1) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_ne_zero (r - 1))
    unfold innerDerived reciprocal
    rw [hw, Rat.cast_mul, Rat.cast_natCast, div_right_comm, mul_div_cancel_right₀ _ hn]
    unfold B
    ring

theorem inner_identity_explicit (r t e : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (he : e ≤ 2 * halfDegree r t) :
    InnerIdentity r t e (innerDerived r t (innerCoeff r t e)) := by
  obtain ⟨hb, hp⟩ := inner_fractions_explicit r t e hr h3 he
  exact inner_identity r t e hr h3 (innerCoeff r t e) hb hp

end UniformOddZeta
