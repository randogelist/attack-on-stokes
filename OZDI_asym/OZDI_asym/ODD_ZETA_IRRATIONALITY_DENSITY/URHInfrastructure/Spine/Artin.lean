import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeLog
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProjectAttachment.Spine.Brauer

/-!
# Brauer products from accumulating samples

The signed exponents, the choice of finite Hecke factors and the
arithmetic comparison at a single accumulation point are input for
each Artin object. Meromorphic uniqueness carries the comparison to
all punctured strip germs, including zeros and poles.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.Infrastructure

open Filter TheEndOfRH
open scoped Topology

structure BrauerSamples (H : StripLFamily) (B : NativeArtinMeromorphicFamily) where
  count : B.Object → ℕ
  factors : (L : B.Object) → Fin (count L) → H.Object
  exponent : (L : B.Object) → Fin (count L) → ℤ
  samples : ∀ L, ∃ a : ℂ, InCriticalStrip a ∧ ∃ᶠ z in 𝓝[≠] a,
    B.value L z = (∏ i : Fin (count L), (H.value (factors L i)) ^ (exponent L i)) z

variable {H : StripLFamily} {B : NativeArtinMeromorphicFamily} {A : ArtinOrderFamily}

def BrauerSamples.germs (P : BrauerSamples H B) : BrauerGermFactorization H B where
  count := P.count
  factors := P.factors
  exponent := P.exponent
  local_factorization := by
    intro L s hs
    obtain ⟨a, ha, he⟩ := P.samples L
    have hm : MeromorphicOn
        (∏ i : Fin (P.count L), (H.value (P.factors L i)) ^ (P.exponent L i))
        WX05.strip := by
      apply MeromorphicOn.prod
      intro i _ z hz
      exact (WX05.strip_analytic H (P.factors L i) z hz).meromorphicAt.zpow (P.exponent L i)
    exact WX01.meromorphic_match WX05.strip_preconnected (B.meromorphic L) hm ha hs he

def BrauerSamples.orders (P : BrauerSamples H B) (R : NativeArtinOrderReadout A B) :
    BrauerOrderSupply H A :=
  ProjectAttachment.brauerOfGerms B P.germs R

theorem BrauerSamples.native (P : BrauerSamples H B) (hf : FINITE_HECKE_GRH H) :
    NATIVE_ARTIN_RH B :=
  FINITE_HECKE_TO_NATIVE_ARTIN H B P.germs hf

#print axioms BrauerSamples.germs
#print axioms BrauerSamples.orders
#print axioms BrauerSamples.native

end Secondgen.Admission.OddURH.Infrastructure

end
