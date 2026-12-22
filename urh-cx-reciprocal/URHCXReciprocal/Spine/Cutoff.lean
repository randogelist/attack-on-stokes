import URHCXReciprocal.Spine.Growth

set_option autoImplicit false
noncomputable section
namespace URHCXSpine.Reciprocal

/-!
On the radius 1/2 circle the arithmetic tail estimate costs N^(-4)
and the Taylor coefficient costs 2^(3*q). The following constructor
takes this Cauchy estimate as input and produces the unit-error cutoff.
-/

theorem cutoff_error {q : ℕ} {C e : ℝ} (hc : C ≤ (2 : ℝ)^q)
    (bound : e * ((2 : ℝ)^q)^4 ≤ C * 2^(3*q)) : e ≤ 1 := by
  have cmp : e * ((2 : ℝ)^q)^4 ≤ 1 * ((2 : ℝ)^q)^4 := by
    calc
      _ ≤ C * 2^(3*q) := bound
      _ ≤ (2 : ℝ)^q * 2^(3*q) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = 1 * ((2 : ℝ)^q)^4 := by
        rw [← pow_add, one_mul, ← pow_mul, show q+3*q = q*4 by omega]
  exact le_of_not_gt (fun h => (not_lt_of_ge cmp)
    (mul_lt_mul_of_pos_right h (by positivity)))

structure CauchyData (t : Test) where
  exactCoeff : ℕ → ℂ
  cost : ℕ
  bound : ∀ q : ℕ, 1 ≤ q →
    |(coeff t q).re - (exactCoeff q).re| * ((2 : ℝ)^q)^4 ≤ (cost : ℝ)*2^(3*q) ∧
    |(coeff t q).im - (exactCoeff q).im| * ((2 : ℝ)^q)^4 ≤ (cost : ℝ)*2^(3*q)

def CauchyData.expansion {t : Test} (a : CauchyData t) : Expansion t where
  exactCoeff := a.exactCoeff
  cutoff := a.cost + 1
  tail := by
    intro q hq
    have hc : a.cost ≤ 2^q := by
      have := next_le_pow_two q
      omega
    have bound : (a.cost : ℝ) ≤ 2^q := by exact_mod_cast hc
    have part := a.bound q (by omega)
    exact ⟨cutoff_error bound part.1, cutoff_error bound part.2⟩

end URHCXSpine.Reciprocal
end
