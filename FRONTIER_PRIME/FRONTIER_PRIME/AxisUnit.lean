import FRONTIER_PRIME.UniformChebotarev
import FRONTIER_PRIME.AxisUnit.AxisIdentity
import FRONTIER_PRIME.AxisUnit.KernelSeries

/-!
# FRONTIER_PRIME — positive even samples and unit averages

The exact identities reduce to the axis alone. The conditional construction
of the axis takes two classical products. The field RH enters later, in the
quantitative zero bound used for the uniform estimate.
-/

namespace FrontierPrime
open ES UC TheEndOfRH
set_option autoImplicit false

namespace AU

def AxisFamily : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
    ∀ F : DedekindContinuation (ES.KField m n), AxisIdentity F

def ProductFamily : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 2 ∣ m → 1 ≤ n → Squarefree n → Nat.Coprime n m →
    EulerProduct m n ∧ ∀ F : DedekindContinuation (ES.KField m n), HadamardProduct F

theorem axis_family_of_products (h : ProductFamily) : AxisFamily := by
  intro m n hm he hn hs hc F
  obtain ⟨hp,hq⟩ := h m n hm he hn hs hc
  exact axis_of_products hm hn hp (hq F)

end AU

open AU

theorem FRONTIER_PRIME_AXIS_IDENTITY {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {F : DedekindContinuation (KField m n)}
    (he : EulerProduct m n) (hh : HadamardProduct F) : AxisIdentity F :=
  axis_of_products hm hn he hh

theorem FRONTIER_PRIME_UNIT_IDENTITY {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n)
    {F : DedekindContinuation (KField m n)} (ha : AxisIdentity F) : UnitIdentity F :=
  unit_of_axis hm hn ha

theorem FRONTIER_PRIME_IDENTITIES_IFF_AXIS : ExplicitIdentities ↔ AxisFamily := by
  constructor
  · intro h m n hm he hn hs hc F
    exact (h m n hm he hn hs hc F).1
  · intro h m n hm he hn hs hc F
    have ha := h m n hm he hn hs hc F
    exact ⟨ha, unit_of_axis hm hn ha⟩

theorem FRONTIER_PRIME_IDENTITIES_OF_PRODUCTS (h : ProductFamily) : ExplicitIdentities :=
  FRONTIER_PRIME_IDENTITIES_IFF_AXIS.mpr (axis_family_of_products h)

theorem FRONTIER_PRIME_CHEBOTAREV_OF_AXIS (h : AxisFamily) : UniformChebotarev :=
  FRONTIER_PRIME_UNIFORM_CHEBOTAREV (FRONTIER_PRIME_IDENTITIES_IFF_AXIS.mpr h)

theorem FRONTIER_PRIME_CHEBOTAREV_OF_PRODUCTS (h : ProductFamily) : UniformChebotarev :=
  FRONTIER_PRIME_CHEBOTAREV_OF_AXIS (axis_family_of_products h)

theorem FRONTIER_PRIME_TAIL_OF_AXIS (h : AxisFamily)
    (hGRH : CX_DedekindGRH) : RealTailStatement :=
  FRONTIER_PRIME_TAIL_OF_IDENTITIES (FRONTIER_PRIME_IDENTITIES_IFF_AXIS.mpr h) hGRH

theorem FRONTIER_PRIME_TAIL_OF_PRODUCTS (h : ProductFamily)
    (hGRH : CX_DedekindGRH) : RealTailStatement :=
  FRONTIER_PRIME_TAIL_OF_AXIS (axis_family_of_products h) hGRH

end FrontierPrime
