import TheEndOfRH.GL2LitSym.Spine.Lifts
import TheEndOfRH.GL2LitSym.Spine.Separation

/-!
The forward Rankin–Selberg comparison. The input describes two asymptotic
expansions, the support of the real zeros and the orders of the deleted
local factors. There is no assumption of uniform grid separation.
-/

set_option autoImplicit false
noncomputable section

namespace R07GL2.LitSym

open GrandRHGL12.Arithmetic R07GL2.GoodEuler R07GL2.GoodGrid Filter
open scoped NumberField Classical BigOperators

universe u
variable {K : Type u} [Field K] [NumberField K]

/-- V(t) represents the incomplete self-pair at −t. -/
def leading (V : ℝ → ℝ) (t : ℝ) : ℝ := ((2 : ℝ)^(1+t) - 1) * V t

/-- Two scales of the same Riesz expansion, with a uniform geometric
error. The classical decay rate 1/√2 is strictly below 3/4. -/
def Expansions (F : CuspEigen K) (V : ℝ → ℝ) : Prop :=
  ∃ C ρ : ℝ, 0 ≤ C ∧ 0 ≤ ρ ∧ ρ < 3/4 ∧
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) (1/4),
      ∃ b e₁ e₂ : ℝ,
        riesz (smoothing K) (2^n) (coeff F n) t = b + V t + e₁ ∧
        riesz (smoothing K) (cutoff n) (coeff F n) t =
          (2 : ℝ)^(1+t) * b + V t + e₂ ∧
        |(2 : ℝ)^(1+t) * e₁| + |e₂| ≤ C * ρ^n

theorem approximation {F : CuspEigen K} {V : ℝ → ℝ} (h : Expansions F V) :
    ∀ᶠ n in atTop, ∀ k : ℕ, OnGrid n k →
      |stage F n (mesh n k) - leading V (mesh n k)| ≤ gate n / 4 := by
  obtain ⟨C, ρ, _, hρ, hr, hrows⟩ := h
  filter_upwards [eventually_ge_atTop 1, hrows,
    geometric_error (C := C) hρ hr] with n hn hrow hgate
  intro k hk
  obtain ⟨hlo, hhi⟩ := mesh_bounds (show 0 < n from hn) hk
  have ht : mesh n k ∈ Set.Icc (0 : ℝ) (1/4) :=
    ⟨(by positivity : 0 ≤ 1 / (n : ℝ)).trans hlo, hhi⟩
  obtain ⟨b, e₁, e₂, h₁, h₂, hsmall⟩ := hrow (mesh n k) ht
  unfold stage leading
  rw [cancel_main (smoothing K) n (coeff F n) (mesh n k) b (V (mesh n k))
    e₁ e₂ h₁ h₂, add_sub_cancel_left]
  exact (abs_sub _ _).trans (hsmall.trans hgate)

/-- The classical self-pair obligations for this actual vector. The
divisor implication only concerns positive t. The unit at zero may still
vanish elsewhere before the lift conjecture is used. -/
structure Comparison (D : Parameters K) (F : CuspEigen K) where
  value : ℝ → ℝ
  expansions : Expansions F value
  divisor : ∀ t : ℝ, 0 < t → t ≤ 1/4 → leading value t = 0 →
    ∃ v, omitted F v ∧ 2 * thetaOn D F v = t
  pole : Place K → ℕ
  degree : ∀ v, pole v ≤ 4
  order : ℕ
  order_eq : order + 1 =
    (∑ v ∈ F.bad, pole (.inl v)) + ∑ v : NumberField.InfinitePlace K, pole (.inr v)
  unitPart : ℝ → ℝ
  continuous : ContinuousOn unitPart (Set.Icc (0 : ℝ) (1/4))
  origin : unitPart 0 ≠ 0
  factorization : ∀ t ∈ Set.Icc (0 : ℝ) (1/4), leading value t = t^order * unitPart t

variable {D : Parameters K} {F : CuspEigen K}

/-- The simple pole in the complete product leaves one power to spare. -/
theorem Comparison.order_lt (R : Comparison D F) :
    R.order < 4 * omittedCount F := by
  have hf : (∑ v ∈ F.bad, R.pole (.inl v)) ≤ F.bad.card * 4 := by
    calc
      _ ≤ ∑ _v ∈ F.bad, (4 : ℕ) := Finset.sum_le_sum fun v _ => R.degree (.inl v)
      _ = _ := by simp
  have hi : (∑ v : NumberField.InfinitePlace K, R.pole (.inr v)) ≤
      Fintype.card (NumberField.InfinitePlace K) * 4 := by
    calc
      _ ≤ ∑ _v : NumberField.InfinitePlace K, (4 : ℕ) :=
        Finset.sum_le_sum fun v _ => R.degree (.inr v)
      _ = _ := by simp
  have h := add_le_add hf hi
  rw [← R.order_eq] at h
  unfold omittedCount
  omega

/-- A zero away from the origin would expose an omitted positive exponent. -/
theorem Comparison.nonvanishing (R : Comparison D F)
    (htemp : ∀ v, omitted F v → thetaOn D F v ≤ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1/4), R.unitPart t ≠ 0 := by
  intro t ht
  rcases ht.1.eq_or_lt with hz | hp
  · rw [← hz]
    exact R.origin
  intro hz
  have he : leading R.value t = 0 := by rw [R.factorization t ht, hz, mul_zero]
  obtain ⟨v, hv, heq⟩ := R.divisor t hp ht.2 he
  linarith only [htemp v hv, heq, hp]

/-- Only the forward, omitted-place comparison is needed. -/
theorem Comparison.polynomial (R : Comparison D F)
    (htemp : ∀ v, omitted F v → thetaOn D F v ≤ 0) :
    ∀ᶠ n in atTop, PolynomialPass F n := by
  obtain ⟨c, hc, hlow⟩ :=
    lower_of_unit R.continuous (R.nonvanishing htemp) R.factorization
  have hpoly := eventually_polynomial R.order_lt hc (approximation R.expansions) hlow
  filter_upwards [eventually_ge_atTop 4, hpoly] with n hn h
  exact ⟨hn, h⟩

/-- The arithmetic criterion is eventually true, hence cofinally true. -/
theorem field_test (laws : LocalLaws D) (rows : ∀ F, Nonempty (Comparison D F))
    (lifts : CofinalLifts D) : FieldTest K := by
  intro F M
  obtain ⟨R⟩ := rows F
  have h := R.polynomial fun v _ => all_tempered laws lifts F v
  obtain ⟨n, hn, hp⟩ := ((eventually_ge_atTop M).and h).exists
  exact ⟨n, hn, hp.pass⟩

end R07GL2.LitSym
end
