import FRONTIER_PRIME.DiscriminantBound
import FRONTIER_PRIME.UniformChebotarev.PrimePowers
import FRONTIER_PRIME.UniformChebotarev.Transfer

/-!
# Effective count for the identity class

The first route takes a uniform Dedekind prime-power estimate.
The second derives it with the literal field RH and two exact identities.
The extension in AxisUnit reduces the identities to the axis.
-/

namespace FrontierPrime
open ES UC TheEndOfRH
set_option autoImplicit false

theorem FRONTIER_PRIME_CHEBOTAREV_OF_PSI (h : UniformPsi) : UniformChebotarev :=
  uniform_of_psi h

theorem FRONTIER_PRIME_UNIFORM_PSI (h : ExplicitIdentities) : UniformPsi :=
  uniform_psi_of_identities h

/-- Fieldwise version with a fixed constant. Only this field's identities
and the actual field RH are required, even for the first height v = 2. -/
theorem FRONTIER_PRIME_CHEBOTAREV_EXPLICIT {m n v : ℕ}
    (hm : 2 ≤ m) (hn : 1 ≤ n) (hc : Nat.Coprime n m)
    {F : DedekindContinuation (KField m n)} (ha : AxisIdentity F) (hu : UnitIdentity F)
    (hRH : DedekindFieldRH (KField m n)) (hv : 2 ≤ v) :
    |windowCount fullySplit m n 1 v - liPart 2 v / (degreeK m n : ℝ)| ≤
      (657 * (Real.log 2)⁻¹) * errorSize m n v := by
  have he := count_transfer hm hn hc hv (by norm_num : (0 : ℝ) < 653)
    (fun _ ht _ => psi_bound ha hu hRH ht)
  rw [show (653 : ℝ) + 4 = 657 by norm_num] at he
  exact he

theorem FRONTIER_PRIME_UNIFORM_CHEBOTAREV
    (h : ExplicitIdentities) : UniformChebotarev := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨657 * (Real.log 2)⁻¹, by positivity, ?_⟩
  intro m n hm he hn hs hc hRH v hv
  obtain ⟨F⟩ := hRH.1
  obtain ⟨ha,hu⟩ := h m n hm he hn hs hc F
  exact FRONTIER_PRIME_CHEBOTAREV_EXPLICIT hm hn hc ha hu hRH hv

theorem FRONTIER_PRIME_EFFECTIVE_OF_IDENTITIES
    (h : ExplicitIdentities) : EffectiveSplitting :=
  FRONTIER_PRIME_EFFECTIVE_OF_UNIFORM_CHEBOTAREV (FRONTIER_PRIME_UNIFORM_CHEBOTAREV h)

theorem FRONTIER_PRIME_OF_IDENTITIES (h : ExplicitIdentities) : RequestedStatements :=
  FRONTIER_PRIME_OF_UNIFORM_CHEBOTAREV (FRONTIER_PRIME_UNIFORM_CHEBOTAREV h)

theorem FRONTIER_PRIME_TAIL_OF_IDENTITIES (h : ExplicitIdentities)
    (hGRH : CX_DedekindGRH) : RealTailStatement :=
  FRONTIER_PRIME_TAIL_OF_UNIFORM_CHEBOTAREV (FRONTIER_PRIME_UNIFORM_CHEBOTAREV h) hGRH

end FrontierPrime
