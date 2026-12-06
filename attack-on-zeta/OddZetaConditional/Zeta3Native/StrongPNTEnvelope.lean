import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strong-PNT input and the eventual Chebyshev bound for native zeta-three

The explicit envelope and its literature-hypothesis adapter are extracted from
`randogelist/Smoll-Reemanian` at commit
`533fd6aa43370a55c1f0f66383267e1216a7d863`, file
`SmollReemanian/StrongPNTPrimeAbelEnvelope.lean`.

The namespace is changed to `Zeta3Native`. The shifted-Taylor/RH dependency is
omitted: these declarations use only Mathlib and the definitions in this file.
The intended foundation is Lean 4.33.0 with Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`.

The strong PNT estimate is a visible hypothesis. No axioms are declared here;
the provider theorem is supplied separately. The eventual-bound adapters
are new source candidates, awaiting the assigned remote worker's Lean check.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology

namespace Zeta3Native

/-- Classical strong-PNT decay factor. -/
def strongPNTDecay (c x : ℝ) : ℝ :=
  Real.exp (-c * Real.sqrt (Real.log x))

theorem strongPNTDecay_pos (c x : ℝ) : 0 < strongPNTDecay c x :=
  Real.exp_pos _

/-- An explicit envelope on the literal Mathlib Chebyshev function.
Its construction requires the separately supplied strong-PNT statement. -/
structure StrongPNTExplicitBound where
  amplitude : ℝ
  rate : ℝ
  start : ℝ
  amplitude_nonneg : 0 ≤ amplitude
  rate_pos : 0 < rate
  start_ge_one : 1 ≤ start
  error_bound : ∀ x : ℝ, start ≤ x →
    |Chebyshev.psi x - x| ≤ amplitude * x * strongPNTDecay rate x

/-- A strong-PNT Big-O hypothesis supplies envelope constants and a threshold. -/
theorem strongPNTExplicitBound_of_bigO
    (c : ℝ) (hc : 0 < c)
    (hBigO : Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ => Chebyshev.psi x - x)
      (fun x : ℝ => x * strongPNTDecay c x)) :
    Nonempty StrongPNTExplicitBound := by
  obtain ⟨K, hK, hEventually⟩ :=
    (Asymptotics.isBigO_iff').mp hBigO
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 hEventually
  refine ⟨{
    amplitude := K
    rate := c
    start := max 1 X₀
    amplitude_nonneg := hK.le
    rate_pos := hc
    start_ge_one := le_max_left _ _
    error_bound := ?_
  }⟩
  intro x hx
  have hX₀x : X₀ ≤ x := (le_max_right 1 X₀).trans hx
  have h1x : (1 : ℝ) ≤ x := (le_max_left 1 X₀).trans hx
  have hfactor : 0 ≤ x * strongPNTDecay c x :=
    mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) h1x)
      (strongPNTDecay_pos c x).le
  have h := hX₀ x hX₀x
  simpa only [Real.norm_eq_abs, abs_of_nonneg hfactor, mul_assoc] using h

/-- Adapter from the actual Chebyshev strong-PNT statement with the
literature's real half-power expression. The input remains explicit. -/
theorem strongPNTExplicitBound_of_literatureHypothesis
    (hPNT : ∃ c : ℝ, 0 < c ∧
      Asymptotics.IsBigO Filter.atTop
        (fun x : ℝ => Chebyshev.psi x - x)
        (fun x : ℝ =>
          x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))) :
    Nonempty StrongPNTExplicitBound := by
  rcases hPNT with ⟨c, hc, hBigO⟩
  have hmodel :
      (fun x : ℝ =>
        x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))) =
      (fun x : ℝ => x * strongPNTDecay c x) := by
    funext x
    simp only [strongPNTDecay, Real.sqrt_eq_rpow]
  have hBigO' : Asymptotics.IsBigO Filter.atTop
      (fun x : ℝ => Chebyshev.psi x - x)
      (fun x : ℝ => x * strongPNTDecay c x) := by
    simpa only [hmodel] using hBigO
  exact strongPNTExplicitBound_of_bigO c hc hBigO'

/-- The native strong-PNT decay tends to zero at a positive rate. -/
theorem strongPNTDecay_tendsto_zero (c : ℝ) (hc : 0 < c) :
    Tendsto (strongPNTDecay c) atTop (𝓝 (0 : ℝ)) := by
  have hsqrtlog :
      Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hscaled :
      Tendsto (fun x : ℝ => c * Real.sqrt (Real.log x)) atTop atTop :=
    hsqrtlog.const_mul_atTop hc
  change Tendsto
    (fun x : ℝ => Real.exp (-c * Real.sqrt (Real.log x)))
    atTop (𝓝 (0 : ℝ))
  simpa only [Function.comp_def, neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp hscaled

namespace StrongPNTExplicitBound

/-- Every positive relative Chebyshev error budget is eventually available
from an explicit strong-PNT envelope. -/
theorem eventually_abs_psi_sub_le
    (D : StrongPNTExplicitBound) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, |Chebyshev.psi x - x| ≤ ε * x := by
  have hlim :
      Tendsto (fun x : ℝ => D.amplitude * strongPNTDecay D.rate x)
        atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using
      (strongPNTDecay_tendsto_zero D.rate D.rate_pos).const_mul D.amplitude
  have hsmall :
      ∀ᶠ x : ℝ in atTop,
        D.amplitude * strongPNTDecay D.rate x < ε :=
    hlim.eventually (gt_mem_nhds hε)
  filter_upwards [hsmall, eventually_ge_atTop D.start] with x hxsmall hxstart
  have hxnonneg : 0 ≤ x :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (D.start_ge_one.trans hxstart)
  calc
    |Chebyshev.psi x - x| ≤
        D.amplitude * x * strongPNTDecay D.rate x := D.error_bound x hxstart
    _ = (D.amplitude * strongPNTDecay D.rate x) * x := by ring
    _ ≤ ε * x := mul_le_mul_of_nonneg_right hxsmall.le hxnonneg

/-- The denominator-growth handoff: the literal Chebyshev function eventually
lies below any slope strictly greater than one. -/
theorem eventually_psi_le_linear
    (D : StrongPNTExplicitBound) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ (1 + ε) * x := by
  filter_upwards [D.eventually_abs_psi_sub_le ε hε] with x hx
  have hsub : Chebyshev.psi x - x ≤ ε * x :=
    (le_abs_self (Chebyshev.psi x - x)).trans hx
  calc
    Chebyshev.psi x = (Chebyshev.psi x - x) + x := by ring
    _ ≤ ε * x + x := by
      simpa only [add_comm] using (add_le_add_right hsub x)
    _ = (1 + ε) * x := by ring

end StrongPNTExplicitBound

/-- Direct conditional handoff from the provider's strong-PNT statement to
the eventual Chebyshev upper bound, without a prime-counting intermediate. -/
theorem eventually_psi_le_linear_of_literatureHypothesis
    (hPNT : ∃ c : ℝ, 0 < c ∧
      Asymptotics.IsBigO Filter.atTop
        (fun x : ℝ => Chebyshev.psi x - x)
        (fun x : ℝ =>
          x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, Chebyshev.psi x ≤ (1 + ε) * x := by
  obtain ⟨D⟩ := strongPNTExplicitBound_of_literatureHypothesis hPNT
  exact D.eventually_psi_le_linear ε hε

end Zeta3Native
