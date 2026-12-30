import BUGEAUD_DURAND.NativeCore
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Data.EReal.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Faithful statement-only Lean 4.33 port of the Left To Solve Bugeaud–Durand
endpoint, credited upstream to @cenyejinxi.

Upstream:
https://github.com/lefttosolve2/open-math-agents/blob/main/statements/bugeaud-durand-cantor-irrationality-exponents.lean
Exact audited upstream blob: 9186f018cb4ede5cd6692b5cb1389294b30ea6b1.
Mathematical source: Bugeaud and Durand, arXiv:1305.6501, Conjecture 1.
The two definitions and the proposition are preserved. The upstream open
theorem (with sorry) is deliberately represented as a named Prop, not an
asserted theorem or axiom. Importing this module does not prove main.
-/

namespace OMA.S_bugeaud_durand_cantor_irrationality_exponents

noncomputable def δ : ℝ := Real.log 2 / Real.log 3

noncomputable def irrationalityExponent (x : ℝ) : EReal :=
  sSup (((↑) : ℝ → EReal) '' {s : ℝ | 0 < s ∧
    {pq : ℤ × ℤ | 0 < pq.2 ∧ Int.gcd pq.1 pq.2 = 1 ∧
      |x - (pq.1 : ℝ) / (pq.2 : ℝ)| < (pq.2 : ℝ) ^ (-s)}.Infinite})

/-- The exact upstream theorem TYPE, with no supplied proof. -/
def main : Prop := ∀ t : ℝ, 2 ≤ t →
    dimH {x : ℝ | x ∈ cantorSet ∧ Irrational x ∧ (t : EReal) ≤ irrationalityExponent x} =
      ENNReal.ofReal (max (δ / t) (δ + 2 / t - 1))

end OMA.S_bugeaud_durand_cantor_irrationality_exponents

namespace BugeaudDurand

/-- Stable local alias of the literal remote proposition. -/
abbrev RemoteEndpoint : Prop :=
  OMA.S_bugeaud_durand_cantor_irrationality_exponents.main

/-- Definitional attachment to the exact declaration type, not a proof of it. -/
theorem remote_endpoint_exact :
    RemoteEndpoint ↔
      (∀ t : ℝ, 2 ≤ t →
        dimH {x : ℝ | x ∈ cantorSet ∧ Irrational x ∧
          (t : EReal) ≤ OMA.S_bugeaud_durand_cantor_irrationality_exponents.irrationalityExponent x} =
        ENNReal.ofReal
          (max (OMA.S_bugeaud_durand_cantor_irrationality_exponents.δ / t)
            (OMA.S_bugeaud_durand_cantor_irrationality_exponents.δ + 2 / t - 1))) :=
  Iff.rfl

#check RemoteEndpoint
#print axioms OMA.S_bugeaud_durand_cantor_irrationality_exponents.δ
#print axioms OMA.S_bugeaud_durand_cantor_irrationality_exponents.irrationalityExponent
#print axioms remote_endpoint_exact

end BugeaudDurand
