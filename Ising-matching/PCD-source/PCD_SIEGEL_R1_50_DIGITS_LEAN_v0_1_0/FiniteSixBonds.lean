import RootCertificate
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Finite R=1 wired cubic-box reduction for d=3, q=2.

There are six distinct origin-to-boundary bonds. The 48 bonds entirely in the
wired boundary sum out. A subset containing k of the six remaining bonds has
two wired clusters if k=0 and one otherwise. The event that the origin reaches
the boundary is exactly k>0. The binomial multiplicity is Nat.choose 6 k.

The formulas below explicitly retain all six bonds. The source formalizes
their finite partition polynomials and links their half-probability root to
the certified endpoint. It does not formalize the infinite-volume limit or
the integral/series definition of the Siegel-G function.
-/

namespace PCD.SiegelEndpoint

def sixBondPartition (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 7,
    (Nat.choose 6 k : ℝ) * (if k = 0 then 4 else 2) *
      p ^ k * (1 - p) ^ (6 - k)

def sixBondConnected (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 7,
    (Nat.choose 6 k : ℝ) * (if k = 0 then 0 else 2) *
      p ^ k * (1 - p) ^ (6 - k)

noncomputable def sixBondProbability (p : ℝ) : ℝ :=
  sixBondConnected p / sixBondPartition p

theorem sixBondPartition_formula (p : ℝ) :
    sixBondPartition p = 2 * (1 + (1 - p) ^ 6) := by
  norm_num [sixBondPartition, Finset.sum_range_succ, Nat.choose]
  ring

theorem sixBondConnected_formula (p : ℝ) :
    sixBondConnected p = 2 * (1 - (1 - p) ^ 6) := by
  norm_num [sixBondConnected, Finset.sum_range_succ, Nat.choose]
  ring

theorem sixBondProbability_formula (p : ℝ) :
    sixBondProbability p = (1 - (1 - p) ^ 6) / (1 + (1 - p) ^ 6) := by
  rw [sixBondProbability, sixBondConnected_formula, sixBondPartition_formula]
  have hden : 1 + (1 - p) ^ 6 ≠ 0 := by positivity
  field_simp [hden]

theorem sixBondProbability_endpoint :
    sixBondProbability endpoint = (1 : ℝ) / 2 := by
  have hpow : (1 - endpoint) ^ 6 = (1 : ℝ) / 3 := by
    nlinarith [endpoint_spec]
  rw [sixBondProbability_formula, hpow]
  norm_num

#print axioms sixBondProbability_endpoint

end PCD.SiegelEndpoint
