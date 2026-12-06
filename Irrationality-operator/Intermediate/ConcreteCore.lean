import Intermediate.LacunaryCore

/-! Definitions for the concrete cubic lacunary witness.
No edge or bridge is imported by this shared interface. -/
namespace IrrationalityOperator.Intermediate

noncomputable def ternaryValue : ℝ :=
  seriesValue (fun _ : ℕ => 1) (lacunaryB 2 3 1 1)

def ternaryDenominator (n : ℕ) : ℤ :=
  (2 : ℤ)^(3^n) + 1

def ternaryFactor (n : ℕ) : ℤ :=
  ((2 : ℤ)^(3^n))^2 - (2 : ℤ)^(3^n) + 1

def ternaryNumerator : ℕ → ℤ
  | 0 => 1
  | n + 1 => ternaryFactor n * ternaryNumerator n + 1

end IrrationalityOperator.Intermediate
