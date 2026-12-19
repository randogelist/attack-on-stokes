import OZDI_asym.Spine.Prime
import PreLean.Spine.Admission.PAHVRLeading

/-! The leading term and a common numerical threshold for all fixed tests. -/

noncomputable section

namespace Secondgen.Admission.OZDIAsym

open Filter
open scoped Topology

theorem leading {P : Test} (hp : P ≠ 0) :
    ∃ k : ℕ, (∀ n, n < k → coefficients P (n + 1) = 0) ∧
      coefficients P (k + 1) ≠ 0 ∧
      Tendsto (fun r : ℕ => value P r / (point k : ℂ) ^ r)
        atTop (𝓝 (coefficients P (k + 1))) := by
  classical
  have hex := exists_coefficient hp
  let k := Nat.find hex
  have hk : coefficients P (k + 1) ≠ 0 := Nat.find_spec hex
  have hmin : ∀ n, n < k → coefficients P (n + 1) = 0 :=
    fun _ hn => not_ne_iff.mp (Nat.find_min hex hn)
  refine ⟨k, hmin, hk, ?_⟩
  apply (gp_leading_limit (fun n => coefficients P (n + 1))
    (coefficients_summable P) k hmin).congr'
  filter_upwards with r
  rw [(moment_hasSum P r).tsum_eq]

/-- point r ^ r is (r+1)^(-2r). Its choice is independent of P. -/
theorem eventual_margin {P : Test} (hp : P ≠ 0) :
    ∀ᶠ r : ℕ in atTop, point r ^ r < ‖value P r‖ := by
  obtain ⟨k, _, hk, ht⟩ := leading hp
  have hpos (n : ℕ) : 0 < point n := by unfold point; positivity
  have hratio : point (k + 1) / point k < 1 :=
    (div_lt_one (hpos k)).mpr (point_strictAnti (Nat.lt_succ_self k))
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (hpos (k + 1)).le (hpos k).le) hratio
  have hhalf := half_pos (norm_pos_iff.mpr hk)
  filter_upwards [eventually_ge_atTop (k + 1),
    hs.eventually (gt_mem_nhds hhalf),
    ht.norm.eventually (lt_mem_nhds (half_lt_self (norm_pos_iff.mpr hk)))]
    with r hr hsmall hlarge
  have h : (point (k + 1) / point k) ^ r < ‖value P r / (point k : ℂ) ^ r‖ :=
    lt_trans hsmall hlarge
  rw [div_pow, norm_div, norm_pow, Complex.norm_of_nonneg (hpos k).le] at h
  have h' : point (k + 1) ^ r < ‖value P r‖ :=
    (div_lt_div_iff_of_pos_right (pow_pos (hpos k) r)).mp h
  exact lt_of_le_of_lt (pow_le_pow_left₀ (hpos r).le (point_strictAnti.antitone hr) r) h'

theorem eventual_nonzero {P : Test} (hp : P ≠ 0) :
    ∀ᶠ r : ℕ in atTop, value P r ≠ 0 := by
  filter_upwards [eventual_margin hp] with r hr
  exact norm_pos_iff.mp (lt_of_le_of_lt (pow_nonneg (point_mem r).1 r) hr)

end Secondgen.Admission.OZDIAsym

end
