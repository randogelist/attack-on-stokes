import Intermediate.LacunaryCore
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Independent analytic edge: subexponential weights give a summable
lacunary majorant. No other edge or bridge is imported. -/

open Filter Topology

namespace IrrationalityOperator.Intermediate

/-- The stated growth condition gives the concrete eventual term estimate. -/
theorem E07_lacunary_term_envelope (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 2 ≤ b) (hd : 3 ≤ d) (he : 0 < e)
    (hgrowth : Tendsto
      (fun j : ℕ => Real.log (1 + (w j : ℝ)) / (d : ℝ)^j)
      atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j →
      seriesTerm (lacunaryA e w) (lacunaryB b d c e) j ≤
        Real.exp (-(3/4 : ℝ) * (d : ℝ)^j * Real.log (b : ℝ)) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have heR : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he
  have hbpos : 0 < (b : ℝ) := by linarith
  have hdpos : 0 < (d : ℝ) := by linarith
  have hlogpos : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hcut : (0 : ℝ) < Real.log (b : ℝ) / 4 := by positivity
  have hsmall : ∀ᶠ j : ℕ in atTop,
      Real.log (1 + (w j : ℝ)) / (d : ℝ)^j < Real.log (b : ℝ) / 4 :=
    hgrowth.eventually (gt_mem_nhds hcut)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hsmall
  refine ⟨N, ?_⟩
  intro j hj
  have hdp : 0 < (d : ℝ)^j := pow_pos hdpos j
  have hbp : 0 < (b : ℝ)^(d^j) := pow_pos hbpos (d^j)
  have hw0 : (0 : ℝ) ≤ (w j : ℝ) := by positivity
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := by positivity
  have hden : 0 < (e : ℝ) * (b : ℝ)^(d^j) + (c : ℝ) := by positivity
  have hlog : Real.log (1 + (w j : ℝ)) ≤
      (Real.log (b : ℝ) / 4) * (d : ℝ)^j :=
    ((div_lt_iff₀ hdp).1 (hN j hj)).le
  have hw : (w j : ℝ) ≤
      Real.exp ((Real.log (b : ℝ) / 4) * (d : ℝ)^j) := by
    have h := Real.le_exp_of_log_le hlog
    linarith
  have hterm : seriesTerm (lacunaryA e w) (lacunaryB b d c e) j ≤
      (w j : ℝ) / (b : ℝ)^(d^j) := by
    simp only [seriesTerm, lacunaryA, lacunaryB, Nat.cast_add,
      Nat.cast_mul, Nat.cast_pow]
    apply (div_le_iff₀ hden).2
    have hidentity :
        ((w j : ℝ) / (b : ℝ)^(d^j)) *
            ((e : ℝ) * (b : ℝ)^(d^j) + (c : ℝ)) =
          (e : ℝ) * (w j : ℝ) +
            ((w j : ℝ) / (b : ℝ)^(d^j)) * (c : ℝ) := by
      field_simp [hbp.ne']
      <;> ring
    rw [hidentity]
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hw0 hbp.le) hc0)
  have hquot : (w j : ℝ) / (b : ℝ)^(d^j) ≤
      Real.exp ((Real.log (b : ℝ) / 4) * (d : ℝ)^j) /
        (b : ℝ)^(d^j) := by
    simpa only [div_eq_mul_inv] using
      mul_le_mul_of_nonneg_right hw (inv_nonneg.mpr hbp.le)
  have hbaseexp : Real.exp ((d : ℝ)^j * Real.log (b : ℝ)) =
      (b : ℝ)^(d^j) := by
    rw [← Nat.cast_pow, Real.exp_nat_mul, Real.exp_log hbpos]
  calc
    seriesTerm (lacunaryA e w) (lacunaryB b d c e) j ≤
        (w j : ℝ) / (b : ℝ)^(d^j) := hterm
    _ ≤ Real.exp ((Real.log (b : ℝ) / 4) * (d : ℝ)^j) /
        (b : ℝ)^(d^j) := hquot
    _ = Real.exp (-(3/4 : ℝ) * (d : ℝ)^j * Real.log (b : ℝ)) := by
      rw [← hbaseexp, ← Real.exp_sub]
      congr 1
      ring

/-- The same growth hypothesis makes the nonnegative lacunary series summable. -/
theorem E07_lacunary_summable (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 2 ≤ b) (hd : 3 ≤ d) (he : 0 < e)
    (hgrowth : Tendsto
      (fun j : ℕ => Real.log (1 + (w j : ℝ)) / (d : ℝ)^j)
      atTop (𝓝 0)) :
    Summable (seriesTerm (lacunaryA e w) (lacunaryB b d c e)) := by
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogpos : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hpower : ∀ j : ℕ, (j : ℝ) + 1 ≤ (d : ℝ)^j := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
      have hd0 : (0 : ℝ) ≤ (d : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right ih hd0
      have haux := mul_nonneg hj0 (show (0 : ℝ) ≤ (d : ℝ) - 1 by linarith)
      rw [pow_succ]
      simp only [Nat.cast_add, Nat.cast_one]
      nlinarith
  have hrate : -(3/4 : ℝ) * Real.log (b : ℝ) < 0 := by nlinarith
  have hmajorant : Summable (fun j : ℕ =>
      Real.exp (-(3/4 : ℝ) * (d : ℝ)^j * Real.log (b : ℝ))) := by
    have hs := Real.summable_exp_nat_mul_of_ge hrate
      (f := fun j : ℕ => (d : ℝ)^j)
      (fun j => le_trans (le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 1))
        (hpower j))
    refine hs.congr ?_
    intro j
    congr 1
    ring
  obtain ⟨N, hN⟩ := E07_lacunary_term_envelope b d c e w hb hd he hgrowth
  have hmajorantTail : Summable (fun j : ℕ =>
      Real.exp (-(3/4 : ℝ) * (d : ℝ)^(j + N) * Real.log (b : ℝ))) :=
    (summable_nat_add_iff N).2 hmajorant
  apply (summable_nat_add_iff N).1
  exact hmajorantTail.of_nonneg_of_le
    (fun j => by unfold seriesTerm; positivity)
    (fun j => hN (j + N) (Nat.le_add_left N j))

end IrrationalityOperator.Intermediate
