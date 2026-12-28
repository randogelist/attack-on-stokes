import GL2RankinSelbergProducts.Spine.Reduced

/-! Drop the eighth entry before constructing PairingData. Using traceLaws
here would be circular because that theorem already takes the record. -/
set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts
open GL2Improvement GL2Improvement.Native GL2PairingData
open GrandRHGL12.Arithmetic
open GL2Mismatch (Pair Row traceRow hecke)

section
variable {V : Type*} {R : Places V} {x y : V × ℕ → ℝ}

structure Seven (R : Places V) (x y : V × ℕ → ℝ) : Prop where
  oo : Entry R x y .one .one 1
  ou : Entry R x y .one .u 0
  ov : Entry R x y .one .v 0
  ow : Entry R x y .one .w 0
  uv : Entry R x y .u .v 0
  uw : Entry R x y .u .w 0
  ww : Entry R x y .w .w 1

theorem Eight.seven (B : Eight R x y) : Seven R x y :=
  ⟨B.oo, B.ou, B.ov, B.ow, B.uv, B.uw, B.ww⟩

theorem double_product {a b : ℝ} (h : fourth a = fourth b)
    (h₂ : fourth ((a-2)^2) = fourth ((b-2)^2)) :
    adj a * fourth a = adj b * fourth a := by
  by_cases e : a = b
  · rw [e]
  obtain ⟨hs, hp, _⟩ := GL2Improvement.double_gap h h₂ e
  have hw : fourth a = 0 := by
    unfold fourth
    linear_combination a * hs - hp
  rw [hw, mul_zero, mul_zero]

theorem Seven.eight (B : Seven R x y)
    (eq : ∀ i, adj (x i) * fourth (x i) = adj (y i) * fourth (x i)) :
    Eight R x y := by
  have ce : grouped R (row x y .v) (row x y .w) =
      grouped R (row x y .u) (row x y .w) := by
    funext n
    unfold grouped
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg (fun z : ℝ => R.weight i * z) (eq i).symm
  have A : Factor R (row x y .u) (row x y .w) 0 := Classical.choice B.uw
  refine ⟨B.oo, B.ou, B.ov, B.ow, B.uv, B.uw, ?_, B.ww⟩
  refine ⟨⟨A.H, A.order, ?_, A.origin, A.other⟩⟩
  rw [ce]
  exact A.expansion

end

universe u
variable {K : Type u} [Field K] [NumberField K]

/- Private doubling lemmas adapted from the parent Native.lean, at the same
source revision. These need only the defining trace recurrence. -/
private theorem ratio_double (b : ℝ) (r : ℕ) :
    ratioTrace b (r * 2) = ratioTrace b r ^ 2 - 2 := by
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq ((b : ℂ) ^ 2 - 4)
    (by decide : 0 < (2 : ℕ))
  let w := ((b : ℂ) + c) / 2
  let z := ((b : ℂ) - c) / 2
  have h : w + z = (b : ℂ) := by unfold w z; ring
  have hz : w * z = 1 := by
    unfold w z
    linear_combination -hc / 4
  have hr : w ^ r * z ^ r = 1 := by rw [← mul_pow, hz, one_pow]
  apply Complex.ofReal_injective
  push_cast
  rw [ratioTrace_powers b w z h hz (r * 2), ratioTrace_powers b w z h hz r,
    pow_mul w, pow_mul z]
  linear_combination -2 * hr

private theorem doubled (u : ℂ) (r : ℕ) :
    tensorTrace u (r * 2) = (tensorTrace u r - 2) ^ 2 := by
  unfold tensorTrace
  rw [ratio_double]
  ring

private theorem trace_double (π : CuspTwo K) (S : Finset (PrimePlace K)) (i : Row S) :
    traceRow π S (i.1, i.2 * 2 + 1) = (traceRow π S i - 2) ^ 2 := by
  change tensorTrace (hecke π i.1.val) (i.2 * 2 + 1 + 1) =
    (tensorTrace (hecke π i.1.val) (i.2 + 1) - 2) ^ 2
  rw [show i.2 * 2 + 1 + 1 = (i.2 + 1) * 2 by omega]
  exact doubled _ _


theorem native_product (D : Pair K) (h : row (x D) (y D) .w = row (x D) (y D) .z)
    (i : Row D.S) : adj (x D i) * fourth (x D i) = adj (y D i) * fourth (x D i) := by
  have he (j : Row D.S) : fourth (x D j) = fourth (y D j) := congrFun h j
  apply double_product (he i)
  have he₂ := he (i.1, i.2 * 2 + 1)
  unfold GL2Improvement.Native.x GL2Improvement.Native.y at he₂ ⊢
  rw [trace_double D.left D.S i, trace_double D.right D.S i] at he₂
  exact he₂

theorem native_equal_iff (D : Pair K) :
    NativePD D True ↔ Seven (places D) (x D) (y D) ∧
      row (x D) (y D) .w = row (x D) (y D) .z := by
  have h := equal_branch (R := places D) (x := x D) (y := y D)
  exact h.trans ⟨fun p => ⟨p.1.seven, p.2⟩,
    fun p => ⟨p.1.eight (native_product D p.2), p.2⟩⟩

end GL2RankinSelbergProducts
end
