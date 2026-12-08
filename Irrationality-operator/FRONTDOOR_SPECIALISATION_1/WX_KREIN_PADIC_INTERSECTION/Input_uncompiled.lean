import FRONTDOOR_SPECIALISATION_1.WX_PADIC_RESIDUE_MAP.Input_uncompiled

/-! WX02: a basis of the literal intersection, quantitative rank and height.
The basis and positivity obligations are not supplied by the residue map. -/
noncomputable section
open Filter
open scoped BigOperators Topology
namespace NumberTheory.FrontdoorSpecialisation1

structure WX_KREIN_PADIC_INTERSECTION (P : PrimeFamily)
    (W1 : WX_PADIC_RESIDUE_MAP P) where
  dimension : PrimeIndex P → ℕ → ℕ
  basisRow : ∀ p h, Fin (dimension p h) → Coeff h
  row_mem : ∀ p h i, PositiveKreinRow h (basisRow p h i) ∧
    residueKernel P W1 p h (basisRow p h i)
  independent : ∀ p h, LinearIndependent ℚ (basisRow p h)
  spans : ∀ p h (v : Coeff h), PositiveKreinRow h v →
    residueKernel P W1 p h v →
      ∃ a : Fin (dimension p h) → ℚ, ∀ j,
        v j = ∑ i : Fin (dimension p h), a i * basisRow p h i j
  kappa : PrimeIndex P → ℝ
  kappa_pos : ∀ p, 0 < kappa p
  rank_lower : ∀ p, ∃ h0 : ℕ, ∀ h, h0 ≤ h →
    kappa p * (7*h : ℕ) ≤ (dimension p h : ℝ)
  heightExponent : PrimeIndex P → ℕ
  integral_rows : ∀ p h i j, ∃ a : ℤ, basisRow p h i j = (a : ℚ)
  height_bound : ∀ p h i j,
    |basisRow p h i j| ≤ ((7*h+1 : ℕ) : ℚ)^(heightExponent p)

def coefficientMatrix (P : PrimeFamily) (W1 : WX_PADIC_RESIDUE_MAP P)
    (W2 : WX_KREIN_PADIC_INTERSECTION P W1) (p : PrimeIndex P) (h : ℕ) :
    Matrix (Fin (W2.dimension p h)) (Fin (7*h+1)) ℝ :=
  fun i j => (W2.basisRow p h i j : ℝ)

end NumberTheory.FrontdoorSpecialisation1
