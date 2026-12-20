import RHRedWeakPNT.Spine.Defs
import KTheta6N.Spine.PNTA_Consequences

/-!
The floor conversion in `fixed_ratio` adapts the proof of
`chebyshev_asymptotic_pnt` in KTheta6N.Spine.PNTA_Consequences, derived
from the contributors to mo271/PrimeNumberTheoremAnd at
04d81b2a68ea3548b9990813fdc463c78511f412 under the Apache License 2.0.
Here we retain the prime powers and take a common cutoff over all residues.
-/

namespace RHRedWeakPNT
open ArithmeticFunction Finset Filter

private theorem fixed_ratio {q a : ℕ} (hq : q ≥ 1) (ha : a.Coprime q) (ha' : a < q) :
    Tendsto (fun x : ℝ => (q.totient : ℝ) * psiAP q a x / x) atTop (nhds 1) := by
  have htot : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hW := WeakPNT_AP hq ha ha'
  simp only [cumsum, ← Nat.Iio_eq_range] at hW
  have hψ (x : ℝ) : psiAP q a x =
      ∑ n ∈ Iio (⌊x⌋₊ + 1), if n % q = a then Λ n else 0 := by
    have hI : Icc 1 ⌊x⌋₊ = (Iio (⌊x⌋₊ + 1)).filter (1 ≤ ·) := by
      ext n
      simp [mem_Icc, mem_filter] <;> omega
    rw [psiAP, hI, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases hn : 1 ≤ n
    · simp [hn]
    · have hzero : n = 0 := by omega
      simp [hzero]
  have hlim : Tendsto (fun x : ℝ => psiAP q a x / (⌊x⌋₊ + 1 : ℝ))
      atTop (nhds (1 / (q.totient : ℝ))) := by
    have heq : (fun x : ℝ => psiAP q a x / (⌊x⌋₊ + 1 : ℝ)) =
        (fun N : ℕ => (∑ n ∈ Iio N, if n % q = a then Λ n else 0) / (N : ℝ)) ∘
          (fun x : ℝ => ⌊x⌋₊ + 1) := by
      ext x
      simp [Function.comp_apply, hψ]
    rw [heq]
    exact hW.comp ((tendsto_add_atTop_nat 1).comp tendsto_nat_floor_atTop)
  have hs : Tendsto (fun x : ℝ => psiAP q a x / x)
      atTop (nhds (1 / (q.totient : ℝ))) := by
    have h := hlim.mul tendsto_floor_add_one_div_self
    rw [mul_one] at h
    refine h.congr' (Eventually.of_forall fun x => ?_)
    change psiAP q a x / (⌊x⌋₊ + 1 : ℝ) * ((⌊x⌋₊ + 1 : ℝ) / x) = psiAP q a x / x
    have hden : (⌊x⌋₊ + 1 : ℝ) ≠ 0 := by positivity
    rw [← mul_div_assoc, div_mul_cancel₀ _ hden]
  have hc : Tendsto (fun _ : ℝ => (q.totient : ℝ)) atTop (nhds (q.totient : ℝ)) :=
    tendsto_const_nhds
  have h := hc.mul hs
  simpa only [← mul_div_assoc, mul_one, div_self htot.ne'] using h

/-- A fixed modulus has one cutoff valid for every reduced residue. -/
theorem fixed_level (q : ℕ) [NeZero q] (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ b : ℕ, b.Coprime q → b < q →
      |(q.totient : ℝ) * psiAP q b x - x| ≤ ε * x := by
  have hq : q ≥ 1 := Nat.pos_of_ne_zero (NeZero.ne q)
  have hall : ∀ᶠ x : ℝ in atTop, ∀ b : Fin q, b.val.Coprime q →
      |(q.totient : ℝ) * psiAP q b.val x - x| ≤ ε * x := by
    rw [Filter.eventually_all]
    intro b
    by_cases hb : b.val.Coprime q
    · have ht := fixed_ratio hq hb b.isLt
      filter_upwards [Metric.tendsto_nhds.mp ht ε hε, eventually_gt_atTop (0 : ℝ)] with x he hx
      intro _
      have hdist : |(q.totient : ℝ) * psiAP q b.val x / x - 1| < ε := by
        simpa only [Real.dist_eq] using he
      have hdiv : (q.totient : ℝ) * psiAP q b.val x / x - 1 =
          ((q.totient : ℝ) * psiAP q b.val x - x) / x := by
        rw [sub_div, div_self hx.ne']
      rw [hdiv, abs_div, abs_of_pos hx] at hdist
      exact ((div_lt_iff₀ hx).mp hdist).le
    · exact Eventually.of_forall fun _ h => (hb h).elim
  filter_upwards [hall] with x hx b hb hbq
  exact hx ⟨b, hbq⟩ hb

end RHRedWeakPNT
