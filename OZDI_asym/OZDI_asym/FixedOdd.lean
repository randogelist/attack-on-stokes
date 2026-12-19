import OZDI_asym.Density
import OZDI_asym.FixedOdd.Envelope
import OZDI_asym.FixedOdd.Polynomial

/-!
# Consecutive derivative orders at the fixed point 3

For n ≥ 20 all integer bivariate tests of positive total degree at most
n − ⌈2n/log n⌉ and height at most n/4 clear a common absolute margin.
The window count and its uniform limit use the same positive-index
convention as OZDI_asym.Density. The new parameter is derivative order.
-/

noncomputable section

open Filter
open scoped Topology

namespace Secondgen.Admission

namespace FixedOdd

def consecutive (n : ℕ) (i : Fin 2) : ℂ :=
  iteratedDeriv (n + i.val) riemannZeta (3 : ℂ)

/-- Formula (1a) for an arbitrary polynomial in the order-dependent box. -/
theorem elementary_margin (n : ℕ) (hn : 20 ≤ n) (P : MvPolynomial (Fin 2) ℤ)
    (hp : 0 < P.totalDegree) (hdeg : P.totalDegree ≤ degreeCap n)
    (hcoeff : ∀ d ∈ P.support, |((P.coeff d : ℤ) : ℝ)| ≤ (n : ℝ) / 4) :
    (2 / 5 : ℝ) * scale n < ‖MvPolynomial.aeval (consecutive n) P‖ := by
  obtain ⟨hx, hd, hr, hu, hg⟩ := ratio_bounds n hn
  have hD : (size (n + 1) / size n) ^ degreeCap n ≤ size n :=
    (pow_le_pow_left₀ (zero_lt_one.trans hr).le hu _).trans hd
  have h₁ : ‖consecutive n 1‖ = size n * (size (n + 1) / size n) := by
    change size (n + 1) = _
    rw [mul_comm, div_mul_cancel₀ _ hx.ne']
  have hb := polynomial_margin (consecutive n) (size n) (size (n + 1) / size n)
    ((n : ℝ) / 4) (degreeCap n) rfl h₁ hx hr hD (by positivity) hg P hp hdeg hcoeff
  linarith only [hb, (size_bounds n hn).1, scale_pos n]

def Clears (n : ℕ) : Prop :=
  ∀ P : MvPolynomial (Fin 2) ℤ, 0 < P.totalDegree → P.totalDegree ≤ degreeCap n →
    (∀ d ∈ P.support, |((P.coeff d : ℤ) : ℝ)| ≤ (n : ℝ) / 4) →
    (2 / 5 : ℝ) * scale n < ‖MvPolynomial.aeval (consecutive n) P‖

/-- Count orders in (u,u+L] where some admissible test fails its margin. -/
def failures (u L : ℕ) : ℕ := by
  classical
  exact ((Finset.range L).filter (fun j => ¬ Clears (u + j + 1))).card

theorem window_bound (u L : ℕ) : failures u L ≤ 19 := by
  classical
  unfold failures
  rw [← Finset.card_range 19]
  apply Finset.card_le_card
  intro j hj
  apply Finset.mem_range.mpr
  by_contra! hge
  exact (Finset.mem_filter.mp hj).2 (elementary_margin (u + j + 1) (by omega))

theorem uniform_failure_density :
    Tendsto (fun L : ℕ => ⨆ u : ℕ, (failures u L : ℝ) / L) atTop (𝓝 0) := by
  have bound (L u : ℕ) : (failures u L : ℝ) / L ≤ ((19 : ℕ) : ℝ) / L :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (window_bound u L)) (Nat.cast_nonneg L)
  refine squeeze_zero ?_ (fun L => ciSup_le (bound L))
    (tendsto_const_div_atTop_nhds_zero_nat ((19 : ℕ) : ℝ))
  intro L
  have hb : BddAbove (Set.range fun u : ℕ => (failures u L : ℝ) / L) := by
    refine ⟨((19 : ℕ) : ℝ) / L, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact bound L u
  refine le_trans ?_ (le_ciSup hb 0)
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end FixedOdd

/-- A common tail, a uniform window bound and zero upper Banach density of
failures for the growing family of two-variable tests at the fixed point 3. -/
theorem OZDI_FIXED_ODD_DERIVATIVE_DENSITY :
    (∀ n ≥ 20, FixedOdd.Clears n) ∧
    (∀ u L : ℕ, FixedOdd.failures u L ≤ 19) ∧
    Tendsto (fun L : ℕ => ⨆ u : ℕ, (FixedOdd.failures u L : ℝ) / L) atTop (𝓝 0) :=
  ⟨FixedOdd.elementary_margin, FixedOdd.window_bound, FixedOdd.uniform_failure_density⟩

end Secondgen.Admission

end
