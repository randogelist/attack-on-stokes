import NaturalDensity
import Mathlib.Order.WellFounded
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

noncomputable section
open Filter
open scoped Topology
namespace CollatzAV

def ValuationSequenceControl : Prop :=
  ∃ X T : ℕ → ℕ, StrictMono X ∧ StrictMono T ∧
    (∀ j, 2 ≤ X j) ∧ (∀ j, 0 < T j) ∧
    Tendsto (fun j => Real.log (X j : ℝ) / (T j : ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun j => meanDeficit (X j) (T j) / (T j : ℝ)) atTop (𝓝 0)

theorem SEQUENCE_IMPLIES_VALUATION_CONTROL
    (hV : ValuationSequenceControl) : AveragedValuationControl := by
  obtain ⟨X, T, hXm, hTm, hX2, hTpos, hlog, hmean⟩ := hV
  intro ε hε N
  obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hlog ε hε
  obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp hmean ε hε
  let j := N + J₁ + J₂
  have hNX : N ≤ X j := (show N ≤ j by omega).trans (hXm.id_le j)
  have hNT : N ≤ T j := (show N ≤ j by omega).trans (hTm.id_le j)
  have hTR : (0 : ℝ) < T j := by exact_mod_cast hTpos j
  have hl : |Real.log (X j : ℝ) / (T j : ℝ)| < ε := by
    simpa [Real.dist_eq, abs_div, abs_of_pos hTR] using hJ₁ j (show J₁ ≤ j by omega)
  have hm : |meanDeficit (X j) (T j)| / (T j : ℝ) < ε := by
    simpa [Real.dist_eq, abs_div, abs_of_pos hTR] using hJ₂ j (show J₂ ≤ j by omega)
  refine ⟨X j, T j, hNX, hX2 j, hNT, hTpos j, ?_, ?_⟩
  · exact ((div_lt_iff₀ hTR).mp ((le_abs_self _).trans_lt hl)).le
  · exact ((div_lt_iff₀ hTR).mp hm).le

theorem SEQUENCE_BAD_MASS_TENDS_TO_ZERO
    {X T : ℕ → ℕ} (hX : ∀ j, 0 < X j) (hT : ∀ j, 0 < T j)
    (hlog : Tendsto (fun j => Real.log (X j : ℝ) / (T j : ℝ)) atTop (𝓝 0))
    (hmean : Tendsto (fun j => meanDeficit (X j) (T j) / (T j : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun j => badLogMass (X j)) atTop (𝓝 0) := by
  have hbound : ∀ j, badLogMass (X j) ≤
      (Real.log (X j : ℝ) / (T j : ℝ) +
        meanDeficit (X j) (T j) / (T j : ℝ) * Real.log 2) / kappa := by
    intro j
    have h := BAD_MASS_UPPER_BOUND (hX j) (hT j)
    have ht : (T j : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hT j))
    have hk : kappa ≠ 0 := ne_of_gt kappa_pos
    convert h using 1
    field_simp
  have hlim : Tendsto (fun j =>
      (Real.log (X j : ℝ) / (T j : ℝ) +
        meanDeficit (X j) (T j) / (T j : ℝ) * Real.log 2) / kappa) atTop (𝓝 0) := by
    simpa using (hlog.add (hmean.mul_const (Real.log 2))).div_const kappa
  exact squeeze_zero (fun j => badLogMass_nonneg (X j)) hbound hlim

theorem FULL_SEQUENCE_CONDITIONAL_COLLATZ
    (hMazur : MazurNaturalDensityInput)
    (hV : ValuationSequenceControl) : CollatzConjecture :=
  FULL_CONDITIONAL_COLLATZ hMazur (SEQUENCE_IMPLIES_VALUATION_CONTROL hV)

end CollatzAV
