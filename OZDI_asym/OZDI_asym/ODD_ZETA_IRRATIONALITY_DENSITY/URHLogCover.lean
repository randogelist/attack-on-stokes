import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.PowerDensity
import Mathlib.Tactic.Linarith

/-!
# Polynomial windows from positive lower logarithmic density

An interval [n,n^d] missing the predicate contributes no new harmonic
mass. The old mass is at most 1 + log n, so the normalized mean at
n^d cannot stay strictly above 1/d along arbitrarily late gaps.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter OZDIAsym.LogarithmicDensity
open scoped Classical

private theorem gap_mass {P : ℕ → Prop} {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N)
    (hgap : ¬ ∃ m : ℕ, n ≤ m ∧ m ≤ N ∧ P m) :
    (∑ i ∈ Finset.Icc 1 N, weight P i / (i : ℝ)) ≤ 1 + Real.log n := by
  have he : (∑ i ∈ Finset.Icc 1 n, weight P i / (i : ℝ)) =
      ∑ i ∈ Finset.Icc 1 N, weight P i / (i : ℝ) := by
    refine Finset.sum_subset ?_ ?_
    · intro i hi
      obtain ⟨hi₁, hin⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨hi₁, hin.trans hN⟩
    · intro i hi hout
      obtain ⟨hi₁, hiN⟩ := Finset.mem_Icc.mp hi
      have hnotle : ¬ i ≤ n := fun hin => hout (Finset.mem_Icc.mpr ⟨hi₁, hin⟩)
      have hni : n ≤ i := (lt_of_not_ge hnotle).le
      have hnot : ¬ P i := fun hp => hgap ⟨i, hni, hiN, hp⟩
      simp [weight, hnot]
  rw [← he]
  calc
    _ ≤ ∑ i ∈ Finset.Icc 1 n, (1 : ℝ) / i :=
      Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_right (weight_le P i) (Nat.cast_nonneg i)
    _ ≤ _ := harmonic_upper n hn

/-- Every fixed positive exponent with reciprocal below the lower
logarithmic density supplies an eventual covering interval. -/
theorem log_cover_of_margin {P : ℕ → Prop} {d : ℕ} (hd : 0 < d)
    (hp : 1 / (d : ℝ) < logLower P) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ m ∧ m ≤ n ^ d ∧ P m := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hb : IsBoundedUnder (· ≥ ·) atTop (mean (weight P)) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall (mean_nonneg (weight_nonneg P)))
  unfold logLower at hp
  obtain ⟨q, hq, hlim⟩ := exists_between hp
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hlim hb)
  have hmargin : 0 < q * (d : ℝ) - 1 := sub_pos.mpr ((div_lt_iff₀ hd').mp hq)
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_ge_atTop N,
    ht.eventually_gt_atTop (1 / (q * (d : ℝ) - 1))] with n hn hnN hlog
  change 1 / (q * (d : ℝ) - 1) < Real.log (n : ℝ) at hlog
  have hpow : n ≤ n ^ d := le_self_pow₀ hn hd.ne'
  have hpos : 0 < Real.log ((n ^ d : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_pos hd' ((one_div_pos.mpr hmargin).trans hlog)
  have hmean := hN (n ^ d) (hnN.trans hpow)
  unfold mean at hmean
  have hmass := (lt_div_iff₀ hpos).mp hmean
  rw [Nat.cast_pow, Real.log_pow] at hmass
  by_contra hgap
  have hu := gap_mass hn hpow hgap
  linarith only [hmass, hu, (div_lt_iff₀ hmargin).mp hlog]

theorem log_cover {P : ℕ → Prop} (hp : 0 < logLower P) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ m ∧ m ≤ n ^ d ∧ P m := by
  obtain ⟨d, hd⟩ := exists_nat_gt (1 / logLower P)
  have hd' := (one_div_pos.mpr hp).trans hd
  exact ⟨d, log_cover_of_margin (Nat.cast_pos.mp hd') ((one_div_lt hd' hp).mpr hd)⟩

/-- A half-density lower bound is enough for the explicit cubic window. -/
theorem log_cover_half {P : ℕ → Prop} (hp : 1 / 2 ≤ logLower P) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n ≤ m ∧ m ≤ n ^ 3 ∧ P m :=
  log_cover_of_margin (by decide : 0 < (3 : ℕ))
    (lt_of_lt_of_le (by norm_num : 1 / ((3 : ℕ) : ℝ) < 1 / 2) hp)

#print axioms log_cover_of_margin
#print axioms log_cover
#print axioms log_cover_half

end Secondgen.Admission.OddURH

end
