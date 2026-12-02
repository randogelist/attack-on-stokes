import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
open Filter Topology

namespace GlobalTheory

theorem logDeriv_eq_order_div_add_analytic :
    ∀ (f : ℂ → ℂ) (p : ℂ), AnalyticAt ℂ f p → (¬ ∀ᶠ s in 𝓝 p, f s = 0) →
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ ∀ᶠ s in 𝓝[≠] p, f s ≠ 0 ∧
        deriv f s / f s = ((analyticOrderNatAt f p : ℕ) : ℂ) / (s - p) + g s := by
  intro f p hf hne
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_ne_top.mp (fun h => hne (analyticOrderAt_eq_top.mp h))
  let m := analyticOrderNatAt f p
  have heq : f =ᶠ[𝓝 p] fun s : ℂ => (s - p) ^ m * g s := by simpa only [smul_eq_mul] using hfg
  refine ⟨logDeriv g, hg.deriv.div hg hg0, ?_⟩
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg0),
      nhdsWithin_le_nhds hg.eventually_analyticAt, nhdsWithin_le_nhds heq,
      nhdsWithin_le_nhds (logDeriv_congr_nhds heq)] with s hsp hgs has hfs hlog
  have hne : s - p ≠ 0 := sub_ne_zero.mpr (show s ≠ p from hsp)
  have hd : HasDerivAt (fun t : ℂ => t - p) 1 s := (hasDerivAt_id s).sub_const p
  refine ⟨hfs ▸ mul_ne_zero (pow_ne_zero _ hne) hgs, ?_⟩
  change logDeriv f s = (m : ℂ) / (s - p) + logDeriv g s
  rw [hlog, logDeriv_mul (f := fun u : ℂ => (u - p) ^ m) (g := g) s (pow_ne_zero m hne) hgs (hd.differentiableAt.pow m) has.differentiableAt,
    logDeriv_fun_pow hd.differentiableAt m, logDeriv_apply, hd.deriv]
  ring

end GlobalTheory
