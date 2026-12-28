import TheEndOfRH.GL2PairingData.Spine.Series

set_option autoImplicit false
noncomputable section
namespace GL2PairingData
open GL2Improvement GL2Improvement.Boundary Filter
open scoped Topology Classical

/-! Alternative to the determinant bound in §4. Use the ordinary product
of the four factors for two distinct constituents, with ONE EXTRA
unramified place removed only from this auxiliary product. The reciprocal
local factor contains 1-q^(-z). If the mixed zero order at 1 were
positive, both possible poles of the completed product would cancel.
The remaining analytic obligations are stated separately at 0 and 1. -/

variable {V : Type*} {R : Places V} {f g : V × ℕ → ℝ}

def omitOne (q : ℝ) (B : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 - Complex.exp (-z * (Real.log q : ℂ))) * B z

theorem omitOne_zero (q : ℝ) (B : ℂ → ℂ) : omitOne q B 0 = 0 := by
  simp [omitOne]

section
open scoped ComplexOrder

/-- B includes all the other reciprocal local factors, including infinity.
The auxiliary series is the ordinary Euler product, never its logarithmic
derivative. Normalization is the coefficient at the positive integer 1. -/
structure Ordinary (k : ℕ) where
  q : ℝ
  q_gt : 1 < q
  B : ℂ → ℂ
  a : ℕ → ℂ
  nonnegative : 0 ≤ a
  unit : a 1 = 1
  abscissa : ℝ
  bound : LSeries.abscissaOfAbsConv a ≤ abscissa
  matchesSeries : {z : ℂ | abscissa < z.re}.EqOn (omitOne q B) (LSeries a)
  away : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → DifferentiableAt ℂ B z
  cancel_one : 0 < k → DifferentiableAt ℂ B 1
  cancel_zero : 0 < k → DifferentiableAt ℂ B 0

/-- The extra place guarantees a zero with no condition on archimedean
parameters. Strict positivity of an entire ordinary series contradicts it. -/
theorem BX02_origin {k : ℕ} (U : Ordinary k) : k = 0 := by
  by_contra hk
  have hp := Nat.pos_of_ne_zero hk
  have hb : Differentiable ℂ U.B := by
    intro z
    by_cases h : z = 0
    · subst z
      exact U.cancel_zero hp
    by_cases e : z = 1
    · subst z
      exact U.cancel_one hp
    exact U.away z h e
  have hf : Differentiable ℂ (omitOne U.q U.B) := by
    unfold omitOne
    fun_prop
  have ha : 0 < U.a 1 := by rw [U.unit]; exact zero_lt_one
  have h := LSeries.positive_of_differentiable_of_eqOn U.nonnegative ha hf
    U.bound U.matchesSeries 0
  rw [Complex.ofReal_zero,omitOne_zero] at h
  exact (lt_irrefl (0:ℂ)) h
end

/-- PoleAt is stated from the right, with a possible zero at the origin
of the boundary parameter. The mixed factor need not start regular. -/
structure Mixed (R : Places V) (f g : V × ℕ → ℝ) where
  H : ℂ → ℂ
  order : ℝ → ℕ
  expansion : Expansion (grouped R f g) H
  poles : ∀ t : ℝ, PoleAt H t (-(order t : ℝ))
  ordinary : Ordinary (order 0)

def Mixed.regular (C : Mixed R f g) : Factor R f g 0 where
  H := C.H
  order := C.order
  expansion := C.expansion
  origin := by simpa only [BX02_origin C.ordinary,Nat.cast_zero,neg_zero] using C.poles 0
  other t _ := C.poles t

end GL2PairingData
end
