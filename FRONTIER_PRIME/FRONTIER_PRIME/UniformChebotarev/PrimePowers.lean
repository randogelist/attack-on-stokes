import FRONTIER_PRIME.UniformChebotarev.Zeros

/-! No asymptotic threshold or field-dependent constant occurs in this step. -/

namespace FrontierPrime.UC
open ES TheEndOfRH
set_option autoImplicit false

theorem psi_bound {m n v : ℕ} {F : DedekindContinuation (KField m n)}
    (h : AxisIdentity F) (hu : UnitIdentity F) (hRH : DedekindFieldRH (KField m n))
    (hv : 2 ≤ v) :
    |psi m n v - (v : ℝ)| ≤ 653 * errorSize m n v := by
  let R := arch (rCount m n) (cCount m n) v
  let Z := (v : ℝ) - 1 - R - psi m n v
  have hz : |Z| ≤ 640 * errorSize m n v := zero_term_bound h hu hRH hv
  have hr : |R| ≤ 12 * errorSize m n v := by
    refine (arch_le (signature_eq m n) (degree_ge_one m n) hv (log_scale hv)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (error_log m n hv) (by norm_num)
  have he : |(1 : ℝ)| ≤ errorSize m n v := by rw [abs_one]; exact error_one m n hv
  calc
    _ = |-(Z + R + 1)| := congrArg (fun x : ℝ => |x|) (by unfold Z; ring)
    _ ≤ |Z| + |R| + |(1 : ℝ)| := by
      rw [abs_neg]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 640 * errorSize m n v + 12 * errorSize m n v + errorSize m n v :=
      add_le_add (add_le_add hz hr) he
    _ = _ := by ring

theorem uniform_psi_of_identities (h : ExplicitIdentities) : UniformPsi := by
  refine ⟨653, by norm_num, ?_⟩
  intro m n hm he hn hs hc hRH v hv
  obtain ⟨F⟩ := hRH.1
  obtain ⟨ha,hu⟩ := h m n hm he hn hs hc F
  exact psi_bound ha hu hRH hv

end FrontierPrime.UC
