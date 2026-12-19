import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Basic

/-! Transport of Taylor data at zero by a field automorphism of the complex
numbers. Only the finite algebraic identities between derivatives are
transported. Uniqueness is applied to two new analytic germs. -/

open Filter Topology

namespace OZDI.FixedPair

def Transports (σ : ℂ ≃+* ℂ) (f g : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧
    ∀ n : ℕ, σ (iteratedDeriv n f 0) = iteratedDeriv n g 0

namespace Transports

variable {σ : ℂ ≃+* ℂ} {f g f' g' : ℂ → ℂ}

theorem const (σ : ℂ ≃+* ℂ) (c : ℂ) :
    Transports σ (fun _ => c) (fun _ => σ c) := by
  refine ⟨analyticAt_const, analyticAt_const, fun n => ?_⟩
  by_cases hn : n = 0 <;> simp [iteratedDeriv_const, hn]

theorem id (σ : ℂ ≃+* ℂ) : Transports σ (fun z => z) (fun z => z) := by
  refine ⟨analyticAt_id, analyticAt_id, fun n => ?_⟩
  by_cases hn : n = 1 <;> simp [iteratedDeriv_fun_id_zero, hn]

theorem add (hf : Transports σ f f') (hg : Transports σ g g') :
    Transports σ (f + g) (f' + g') := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun n => ?_⟩
  rw [iteratedDeriv_add (n := n) hf.1.contDiffAt hg.1.contDiffAt,
      iteratedDeriv_add (n := n) hf.2.1.contDiffAt hg.2.1.contDiffAt,
      map_add, hf.2.2 n, hg.2.2 n]

theorem sub (hf : Transports σ f f') (hg : Transports σ g g') :
    Transports σ (f - g) (f' - g') := by
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, fun n => ?_⟩
  rw [iteratedDeriv_sub (n := n) hf.1.contDiffAt hg.1.contDiffAt,
      iteratedDeriv_sub (n := n) hf.2.1.contDiffAt hg.2.1.contDiffAt,
      map_sub, hf.2.2 n, hg.2.2 n]

theorem mul (hf : Transports σ f f') (hg : Transports σ g g') :
    Transports σ (f * g) (f' * g') := by
  refine ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, fun n => ?_⟩
  rw [iteratedDeriv_mul (n := n) hf.1.contDiffAt hg.1.contDiffAt,
      iteratedDeriv_mul (n := n) hf.2.1.contDiffAt hg.2.1.contDiffAt]
  simp only [map_sum, map_mul, map_natCast, hf.2.2, hg.2.2]

theorem pow (hf : Transports σ f f') (n : ℕ) : Transports σ (f ^ n) (f' ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    simpa only [map_one] using const σ 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul hf

theorem comp_neg (hf : Transports σ f f') :
    Transports σ (fun z => f (-z)) (fun z => f' (-z)) := by
  have hn : AnalyticAt ℂ (fun z : ℂ => -z) 0 := analyticAt_id.neg
  refine ⟨hf.1.comp_of_eq hn (neg_zero), hf.2.1.comp_of_eq hn (neg_zero), fun n => ?_⟩
  simp only [iteratedDeriv_comp_neg, neg_zero, smul_eq_mul, map_mul,
    map_pow, map_neg, map_one, hf.2.2]

/-- Equality of the input germs gives equality of the transported germs.
The two output Taylor series coincide term by term and have unique sums. -/
theorem transfer (hf : Transports σ f f') (hg : Transports σ g g')
    (heq : f =ᶠ[𝓝 (0 : ℂ)] g) : f' =ᶠ[𝓝 (0 : ℂ)] g' := by
  have hcoeff :
      (fun n : ℕ => iteratedDeriv n f' 0 / (n.factorial : ℂ)) =
      (fun n : ℕ => iteratedDeriv n g' 0 / (n.factorial : ℂ)) := by
    funext n
    rw [← hf.2.2 n, ← hg.2.2 n, heq.iteratedDeriv_eq n]
  have hs := hf.2.1.hasFPowerSeriesAt
  rw [hcoeff] at hs
  filter_upwards [hs.eventually_hasSum_sub,
    hg.2.1.hasFPowerSeriesAt.eventually_hasSum_sub] with z hz hz'
  exact hz.unique hz'

end Transports
end OZDI.FixedPair
