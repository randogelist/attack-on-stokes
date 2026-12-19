import OZDI_FIXED_PAIR_RECOVERY.Spine.Transport
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! For a germ with zero constant term, its exponential and the germ
itself have the same stabilizer on Taylor coefficients. -/

noncomputable section

open Filter Topology

namespace OZDI.FixedPair

def Stable (σ : ℂ ≃+* ℂ) (f : ℂ → ℂ) : Prop := Transports σ f f

private def expLower (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range n,
    (n.choose i : ℂ) * iteratedDeriv (i + 1) f 0 *
      iteratedDeriv (n - i) (fun z => Complex.exp (f z)) 0

private theorem exp_step (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0)
    (n : ℕ) :
    iteratedDeriv (n + 1) (fun z => Complex.exp (f z)) 0 =
      expLower f n + iteratedDeriv (n + 1) f 0 := by
  have hg : AnalyticAt ℂ (fun z => Complex.exp (f z)) 0 := hf.cexp'
  have hd : deriv (fun z => Complex.exp (f z)) =ᶠ[𝓝 (0 : ℂ)]
      (deriv f * (fun z => Complex.exp (f z))) := by
    filter_upwards [Complex.analyticAt_iff_eventually_differentiableAt.mp hf] with z hz
    exact hz.hasDerivAt.cexp.deriv.trans (mul_comm _ _)
  rw [iteratedDeriv_succ', hd.iteratedDeriv_eq n,
    iteratedDeriv_mul (n := n) hf.deriv.contDiffAt hg.contDiffAt,
    Finset.sum_range_succ]
  simp only [expLower, ← iteratedDeriv_succ', Nat.choose_self, Nat.cast_one, one_mul,
    Nat.sub_self, iteratedDeriv_zero, h0, Complex.exp_zero, mul_one]

private theorem expLower_fixed (σ : ℂ ≃+* ℂ) (f : ℂ → ℂ) (n : ℕ)
    (hf : ∀ i < n + 1, σ (iteratedDeriv i f 0) = iteratedDeriv i f 0)
    (hg : ∀ i < n + 1, σ (iteratedDeriv i (fun z => Complex.exp (f z)) 0) =
      iteratedDeriv i (fun z => Complex.exp (f z)) 0) :
    σ (expLower f n) = expLower f n := by
  unfold expLower
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hil : i < n := Finset.mem_range.mp hi
  have hsub : n - i < n + 1 := Nat.lt_succ_of_le (Nat.sub_le n i)
  rw [map_mul, map_mul, map_natCast, hf (i + 1) (Nat.succ_lt_succ hil), hg (n - i) hsub]

theorem stable_exp_iff (σ : ℂ ≃+* ℂ) (f : ℂ → ℂ)
    (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) :
    Stable σ (fun z => Complex.exp (f z)) ↔ Stable σ f := by
  have hg : AnalyticAt ℂ (fun z => Complex.exp (f z)) 0 := hf.cexp'
  constructor
  · intro h
    refine ⟨hf, hf, fun n => ?_⟩
    refine Nat.strong_induction_on n ?_
    intro m ih
    cases m with
    | zero => simp [iteratedDeriv_zero, h0]
    | succ k =>
      have hsum := expLower_fixed σ f k ih (fun i _ => h.2.2 i)
      have he := h.2.2 (k + 1)
      rw [exp_step f hf h0 k, map_add, hsum] at he
      exact add_left_cancel he
  · intro h
    refine ⟨hg, hg, fun n => ?_⟩
    refine Nat.strong_induction_on n ?_
    intro m ih
    cases m with
    | zero => simp [iteratedDeriv_zero, h0]
    | succ k =>
      have hsum := expLower_fixed σ f k (fun i _ => h.2.2 i) ih
      rw [exp_step f hf h0 k, map_add, hsum, h.2.2 (k + 1)]

end OZDI.FixedPair
