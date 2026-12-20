import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Strip
import TheEndOfRH.Providers.Arithmetic
import ArtinRH.NativeMeromorphicDescent

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.ProjectAttachment

open TheEndOfRH

/-- Each represented Hecke function has finite analytic order everywhere on the strip.
The witness of a nonzero value is part of the strip family itself. -/
theorem heckeOrderFinite (H : StripLFamily) (L : H.Object) {s : ℂ}
    (hs : InCriticalStrip s) : analyticOrderAt (H.value L) s ≠ ⊤ := by
  obtain ⟨z, hz, hn⟩ := H.nonzero L
  have ha := WX05.strip_analytic H L
  have h0 := (ha z hz).analyticOrderAt_eq_zero.mpr hn
  have hz' : analyticOrderAt (H.value L) z ≠ ⊤ := by simp [h0]
  exact ha.analyticOrderAt_ne_top_of_isPreconnected WX05.strip_preconnected hz hs hz'

theorem heckeOrderCast (H : StripLFamily) (L : H.Object) {s : ℂ}
    (hs : InCriticalStrip s) :
    meromorphicOrderAt (H.value L) s =
      ((analyticOrderNatAt (H.value L) s : ℤ) : WithTop ℤ) := by
  rw [(WX05.strip_analytic H L s hs).meromorphicOrderAt_eq,
    ← Nat.cast_analyticOrderNatAt (heckeOrderFinite H L hs), ENat.map_natCast]

private theorem castOrderSum {ι : Type} (t : Finset ι) (v : ι → ℤ) :
    ((∑ i ∈ t, v i : ℤ) : WithTop ℤ) = ∑ i ∈ t, (v i : WithTop ℤ) := by
  classical
  induction t using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, WithTop.coe_zero]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, WithTop.coe_add, ih]

/-- Supply the exact signed-order identity using punctured germ equalities.
The arithmetic factorization and identification of the represented orders are inputs. -/
def brauerOfGerms {H : StripLFamily} {A : ArtinOrderFamily}
    (B : NativeArtinMeromorphicFamily) (P : BrauerGermFactorization H B)
    (R : NativeArtinOrderReadout A B) : BrauerOrderSupply H A where
  heckeOrder L s := (analyticOrderNatAt (H.value L) s : ℤ)
  order_readout := by
    intro L s _ hn
    apply apply_eq_zero_of_analyticOrderNatAt_ne_zero
    intro h
    apply hn
    rw [h, Nat.cast_zero]
  count L := P.count (R.embed L)
  factor L := P.factors (R.embed L)
  exponent L := P.exponent (R.embed L)
  signed_identity := by
    intro L s hs
    have hm (i : Fin (P.count (R.embed L))) :
        MeromorphicAt (H.value (P.factors (R.embed L) i)) s :=
      (WX05.strip_analytic H _ s hs).meromorphicAt
    apply WithTop.coe_inj.mp
    rw [R.exact_order L s hs,
      meromorphicOrderAt_congr (P.local_factorization (R.embed L) s hs),
      meromorphicOrderAt_prod (fun i _ => (hm i).zpow (P.exponent (R.embed L) i)),
      castOrderSum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [meromorphicOrderAt_zpow (hm i), heckeOrderCast H _ hs, WithTop.coe_mul]

#print axioms heckeOrderCast
#print axioms brauerOfGerms

end Secondgen.Admission.OddURH.ProjectAttachment

end
