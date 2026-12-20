import RHRedPrimeRootDisc.Spine.Peak
import RHRedDiscNext.Spine.Mass

/-! For the bases occurring in the compact parameters, the predecessor
estimate applies at the original modulus for every admissible exponent. -/

namespace RHRedDiscNext
open PrimeSeedAdmissibility Filter

/-- Every sufficiently wide logarithmic window starting at U ≥ W contains
a prime root in the prescribed residue class. -/
theorem root_window (M A : ℕ) [NeZero M] (hM : 4 ∣ M) (h210 : 210 ∣ M) :
    ∀ᶠ W : ℝ in atTop, ∀ k : ℕ, 1 < k → ((M ^ k : ℕ) : ℝ) ≤ W ^ A →
      ∀ U : ℝ, W ≤ U → ∃ p : ℕ, IsPrimeRoot p ∧ p ≡ 1 [MOD M ^ k] ∧
        U < Real.log p ∧ Real.log p ≤ U + W := by
  have hm : 1 < M := lt_of_lt_of_le (by decide : 1 < 4)
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne M)) hM)
  obtain ⟨Y, hY⟩ := eventually_atTop.mp (root_of_mass A)
  filter_upwards [RHRedPrimeRootDisc.disc_mass M A hM, eventually_ge_atTop (0 : ℝ),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (2 : ℝ)),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop Y)]
    with W hmass hW h2 hYw k hk hq U hU
  obtain ⟨y, hlo, hhi, hsum⟩ := hmass k hk hq U hU
  have hw : Real.exp W ≤ Real.exp U := Real.exp_le_exp.mpr hU
  have hl : U < Real.log y := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos U) hlo
  have hqy := hq.trans (pow_le_pow_left₀ hW (hU.trans hl.le) A)
  have hq1 : 1 < M ^ k := one_lt_pow₀ hm (by omega)
  have hd : M ∣ M ^ k := by
    simpa only [pow_one] using pow_dvd_pow M (show 1 ≤ k by omega)
  obtain ⟨p, hp, hpq, hxp, hpy⟩ :=
    hY y ((hYw.trans hw).trans hlo.le) (M ^ k) hq1 (dvd_trans h210 hd) hqy
      (Real.exp U) (h2.trans hw) hlo.le hsum
  refine ⟨p, hp, hpq, ?_, ?_⟩
  · simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos U) hxp
  · simpa only [Real.log_exp] using
      Real.log_le_log ((Real.exp_pos U).trans hxp) (hpy.trans hhi)

end RHRedDiscNext
