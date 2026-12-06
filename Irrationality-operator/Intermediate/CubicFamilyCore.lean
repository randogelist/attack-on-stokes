import Intermediate.LacunaryCore

/-! Definitions for the witnessed cubic family, indexed by integer bases b >= 2.
This shared interface imports no edge or bridge. -/
namespace IrrationalityOperator.Intermediate

noncomputable def cubicValue (b : ℕ) : ℝ :=
  seriesValue (fun _ : ℕ => 1) (lacunaryB b 3 1 1)

def cubicDenominator (b n : ℕ) : ℤ :=
  (b : ℤ)^(3^n) + 1

def cubicFactor (b n : ℕ) : ℤ :=
  ((b : ℤ)^(3^n))^2 - (b : ℤ)^(3^n) + 1

def cubicNumerator (b : ℕ) : ℕ → ℤ
  | 0 => 1
  | n + 1 => cubicFactor b n * cubicNumerator b n + 1

noncomputable def cubicFamilyItem (k : ℕ) : ℝ :=
  cubicValue (k + 2)

end IrrationalityOperator.Intermediate
