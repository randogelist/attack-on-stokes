import GL2EligibleCriterion.Spine.Equation

/-! BX08. The GL₂ bound 7/64 puts both tensor polynomials strictly
inside the direct half of the functional equation. -/
set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts.Forward
open Filter
open scoped Topology

def tri (a b : ℂ) : Multiset ℂ :=
  (a / b) ::ₘ 1 ::ₘ (b / a) ::ₘ 0

def pent (a b : ℂ) : Multiset ℂ :=
  (a / b)^2 ::ₘ (a / b) ::ₘ 1 ::ₘ (b / a) ::ₘ (b / a)^2 ::ₘ 0

variable {Q : ℝ} {a b : ℂ}

private theorem satake_pow (hQ : 1 < Q) (ha : ‖a‖ ≤ Q ^ (7/64 : ℝ))
    {n : ℕ} (hn : n ≤ 8) : ‖a‖ ^ n < Q := by
  have he : (7/64 : ℝ) * (n : ℝ) < 1 := by
    have hh : (n : ℝ) ≤ 8 := by exact_mod_cast hn
    linarith
  calc
    ‖a‖ ^ n ≤ (Q ^ (7/64 : ℝ)) ^ n := pow_le_pow_left₀ (norm_nonneg _) ha n
    _ = Q ^ ((7/64 : ℝ) * (n : ℝ)) :=
      (Real.rpow_mul_natCast (zero_le_one.trans hQ.le) _ n).symm
    _ < Q ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hQ he
    _ = Q := Real.rpow_one Q

private theorem quotient_bounds (hQ : 1 < Q) (hd : ‖a * b‖ = 1)
    (ha : ‖a‖ ≤ Q ^ (7/64 : ℝ)) :
    (a / b ≠ 0 ∧ ‖a / b‖ ^ 2 < Q) ∧ ((a / b)^2 ≠ 0 ∧ ‖(a / b)^2‖ ^ 2 < Q) := by
  have hn : a * b ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; exact one_ne_zero)
  have hne := div_ne_zero (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)
  have he : ‖a / b‖ = ‖a‖ ^ 2 := by
    rw [norm_div, div_eq_iff (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hn)),
      pow_two, mul_assoc, ← norm_mul, hd, mul_one]
  refine ⟨⟨hne, ?_⟩, pow_ne_zero 2 hne, ?_⟩
  · rw [he, ← pow_mul]
    exact satake_pow hQ ha (by decide)
  · rw [norm_pow, he, ← pow_mul, ← pow_mul]
    exact satake_pow hQ ha (by decide)

/-- The worst exponent in the squared norm is 8·7/64 = 7/8. -/
theorem tensor_bounds (hQ : 1 < Q) (hd : ‖a * b‖ = 1)
    (ha : ‖a‖ ≤ Q ^ (7/64 : ℝ)) (hb : ‖b‖ ≤ Q ^ (7/64 : ℝ)) :
    SmallRoots Q (({1} : Multiset ℂ) + tri a b) ∧
    SmallRoots Q ((({1} : Multiset ℂ) + tri a b) + pent a b) := by
  obtain ⟨h₁, h₂⟩ := quotient_bounds hQ hd ha
  obtain ⟨h₃, h₄⟩ := quotient_bounds hQ (show ‖b * a‖ = 1 by rw [mul_comm, hd]) hb
  have ho : (1 : ℂ) ≠ 0 ∧ ‖(1 : ℂ)‖ ^ 2 < Q := by simpa using hQ
  have empty : SmallRoots Q 0 := by simp [SmallRoots]
  have cons {z : ℂ} {m : Multiset ℂ} (hz : z ≠ 0 ∧ ‖z‖ ^ 2 < Q)
      (hm : SmallRoots Q m) : SmallRoots Q (z ::ₘ m) := by
    intro x hx
    rcases Multiset.mem_cons.mp hx with e | e
    · subst x
      exact hz
    · exact hm x e
  have add {m n : Multiset ℂ} (hm : SmallRoots Q m) (hn : SmallRoots Q n) :
      SmallRoots Q (m + n) := by
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (hm x) (hn x)
  have ht : SmallRoots Q (({1} : Multiset ℂ) + tri a b) :=
    add (cons ho empty) (cons h₁ (cons ho (cons h₃ empty)))
  exact ⟨ht, add ht (cons h₂ (cons h₁ (cons ho (cons h₃ (cons h₄ empty)))))⟩

/-- The tensor on the left is self-dual. Only the standard factors on
the right still need the generic local bound. -/
structure TensorEquation (q : ℝ) (A B : Multiset ℂ) where
  hq : 1 < q
  phase : ℂ
  phase_unit : ‖phase‖ = 1
  dualB : Multiset ℂ
  directB : SmallRoots q B
  reflectedB : SmallRoots q dualB
  bad : Finset ℝ
  fe : ∀ z : ℂ, z.im ∉ bad →
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ U z ≠ 0 ∧
      localEuler A (reciprocal q phase) *
          localEuler dualB (fun w => reciprocal q phase⁻¹ (1 - w)) =ᶠ[𝓝 z]
        U * (localEuler B (reciprocal q phase) *
          localEuler A (fun w => reciprocal q phase⁻¹ (1 - w)))

/-- Where transfer is already strong no auxiliary twist or bound is needed. -/
def CompareAt (Q : ℝ) (a b : ℂ) (M N : Multiset ℂ) : Prop :=
  M = N ∨ (‖a‖ ≤ Q ^ (7/64 : ℝ) ∧ ‖b‖ ≤ Q ^ (7/64 : ℝ) ∧
    Nonempty (TensorEquation Q M N))

theorem CompareAt.same {M N : Multiset ℂ} (h : CompareAt Q a b M N)
    (bound : 1 < Q → ‖a‖ ≤ Q ^ (7/64 : ℝ) → ‖b‖ ≤ Q ^ (7/64 : ℝ) → SmallRoots Q M) :
    M = N := by
  rcases h with e | ⟨ha, hb, ⟨E⟩⟩
  · exact e
  have hm := bound E.hq ha hb
  exact GL2RankinSelbergProducts.Forward.BX07 (q := Q) {
    hq := E.hq
    phase := E.phase
    phase_unit := E.phase_unit
    dualA := M
    dualB := E.dualB
    directA := hm
    directB := E.directB
    reflectedA := hm
    reflectedB := E.reflectedB
    bad := E.bad
    fe := E.fe }

end GL2RankinSelbergProducts.Forward
end
