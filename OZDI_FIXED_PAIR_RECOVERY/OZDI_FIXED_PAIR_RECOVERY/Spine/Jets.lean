import OZDI_FIXED_PAIR_RECOVERY.Spine.Polynomial
import OZDI_FIXED_PAIR_RECOVERY.Spine.Descent
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Transport of the two numerical Taylor expansions

The automorphism acts only on individual derivatives. Multiplication by
the variable reinstates the simple zero on the negative side.
-/

open Filter Topology Polynomial
namespace OZDI.FixedPair

private theorem jet_zeta_analytic {w : ℂ} (hw : w ≠ 1) :
    AnalyticAt ℂ riemannZeta w := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  have h : ∀ᶠ z in 𝓝 w, z ≠ 1 :=
    (show IsClosed ({1} : Set ℂ) from isClosed_singleton).isOpen_compl.mem_nhds hw
  exact h.mono (fun _ hz => differentiableAt_riemannZeta hz)

private theorem transport_eval_add (σ : ℂ ≃+* ℂ) (f : ℂ → ℂ) (P : Polynomial ℂ)
    (hf : AnalyticAt ℂ f 0)
    (hd : ∀ n : ℕ, σ (iteratedDeriv n f 0) =
        iteratedDeriv n f 0 + (n.factorial : ℂ) * P.coeff n) :
    Transports σ f (fun z => f z + P.eval z) := by
  have hp := analytic_poly P 0
  refine ⟨hf, hf.add hp, ?_⟩
  intro n
  rw [hd n, ← iter_poly P n]
  exact (iteratedDeriv_add (n := n) hf.contDiffAt hp.contDiffAt).symm

private theorem transport_div_factorial (σ : ℂ ≃+* ℂ) (x c : ℂ) (n : ℕ)
    (h : σ (x / (n.factorial : ℂ)) = x / (n.factorial : ℂ) + c) :
    σ x = x + (n.factorial : ℂ) * c := by
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  rw [map_div₀, map_natCast] at h
  rw [(div_eq_iff hn).mp h, add_mul, div_mul_cancel₀ _ hn, mul_comm c]

theorem transport_plus (k : ℕ) (hk : 0 < k) (σ : ℂ ≃+* ℂ) (U : Polynomial ℂ)
    (hU : Changes σ (A k) U) :
    Transports σ (fun z : ℂ => riemannZeta (2 * (k : ℂ) + 1 - z))
      (fun z : ℂ => riemannZeta (2 * (k : ℂ) + 1 - z) + U.eval z) := by
  refine transport_eval_add σ (fun z : ℂ => riemannZeta (2 * (k : ℂ) + 1 - z)) U ?_ ?_
  · have hw : 2 * (k : ℂ) + 1 ≠ 1 := by
      have h : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
      simpa only [ne_eq, add_eq_right] using
        (mul_ne_zero (show (2 : ℂ) ≠ 0 by norm_num) h)
    have ht : AnalyticAt ℂ (fun z : ℂ => 2 * (k : ℂ) + 1 - z) 0 :=
      analyticAt_const.sub analyticAt_id
    exact (jet_zeta_analytic hw).comp_of_eq ht (sub_zero _)
  · intro n
    simp only [iteratedDeriv_comp_const_sub, sub_zero, smul_eq_mul]
    exact transport_div_factorial σ _ (U.coeff n) n (hU n)

theorem transport_minus (k : ℕ) (hk : 0 < k) (σ : ℂ ≃+* ℂ) (V : Polynomial ℂ)
    (hV : Changes σ (B k) V) :
    Transports σ (fun z : ℂ => riemannZeta (-(2 * (k : ℂ)) + z))
      (fun z : ℂ => riemannZeta (-(2 * (k : ℂ)) + z) + z * V.eval z) := by
  have hw : -(2 * (k : ℂ)) ≠ 1 := by
    intro he
    have hr := congrArg Complex.re he
    norm_num [Complex.mul_re] at hr
    linarith [show (0 : ℝ) ≤ k by positivity]
  have ht : AnalyticAt ℂ (fun z : ℂ => -(2 * (k : ℂ)) + z) 0 :=
    analyticAt_const.add analyticAt_id
  have hf : AnalyticAt ℂ (fun z : ℂ => riemannZeta (-(2 * (k : ℂ)) + z)) 0 :=
    (jet_zeta_analytic hw).comp_of_eq ht (add_zero _)
  have hz : riemannZeta (-(2 * (k : ℂ))) = 0 := by
    refine (congrArg riemannZeta ?_).trans
      (riemannZeta_neg_two_mul_nat_add_one (k - 1))
    rw [Nat.cast_sub (show 1 ≤ k from hk)]
    push_cast
    ring
  suffices hh : Transports σ (fun z : ℂ => riemannZeta (-(2 * (k : ℂ)) + z))
      (fun z : ℂ => riemannZeta (-(2 * (k : ℂ)) + z) + (X * V).eval z) by
    simpa only [eval_mul, eval_X] using hh
  refine transport_eval_add σ _ (X * V) hf ?_
  intro n
  simp only [iteratedDeriv_comp_const_add, add_zero]
  cases n with
  | zero => simp [iteratedDeriv_zero, hz]
  | succ i =>
    rw [coeff_X_mul]
    exact transport_div_factorial σ _ (V.coeff i) (i+1) (hV i)

end OZDI.FixedPair
