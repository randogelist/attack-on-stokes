import TheEndOfRH.LiteratureRH.CX_RH01
import TheEndOfRH.LiteratureRH.CX_RH02
import TheEndOfRH.LiteratureRH.CX_RH03
import TheEndOfRH.LiteratureRH.CX_RH04
import TheEndOfRH.LiteratureRH.CX_RH05
import TheEndOfRH.LiteratureRH.CX_RH06
import TheEndOfRH.LiteratureRH.CX_RH07
import TheEndOfRH.LiteratureRH.CX_RH08
import DedekindRH.DownwardsFromRoot

/-!
Native instantiation target for The_end_of_rh (Lean 4.33.0)
Module  TheEndOfRH.LiteratureRH.Native01To08
Source  randogelist/attack-on-stokes@ee1be53f7a57e5ccae80b6c1952e23a7b440b854

Fix H, A and T before supplying proofs. For arithmetic use, identify H with
the complete finite-order Hecke family, A with the signed local orders of
finite-image Artin functions, and T with the corresponding Artin Euler
data. Membership and coverage require separate arithmetic justification.
The project predicates alone do not identify these carriers.

External statement references for future adapters
* https://math.mit.edu/~drew/erh/ (RH, GRH, ERH, Hecke and Artin)
* https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/ (Artin holomorphy)

Only project modules are imported. The declarations below supply no
unconditional proof of an individual CX endpoint.
-/

set_option autoImplicit false

namespace TheEndOfRH.LiteratureRH

/-- The eight existing targets with their original parameter types. -/
structure Native01To08 (H : StripLFamily) (A : ArtinOrderFamily)
    (T : ArtinHolomorphyData) : Prop where
  rh01 : CX_RH01     -- Classical RH
  rh02 : CX_RH02     -- Primitive Dirichlet GRH
  rh03 : CX_RH03     -- Totally real Dedekind RH
  rh04 : CX_RH04     -- CM Dedekind RH
  rh05 : CX_RH05     -- All number fields, including continuation existence
  rh06 : CX_RH06 H   -- Finite-order Hecke GRH with a nonempty carrier
  rh07 : CX_RH07 A   -- Artin zeros and poles in the open strip
  rh08 : CX_RH08 T   -- Entire extension for nontrivial irreducibles

namespace Native01To08

variable {H : StripLFamily} {A : ArtinOrderFamily} {T : ArtinHolomorphyData}

/-- Conductor one gives RH01. Restricting the field in RH05 gives RH03 and RH04. -/
theorem of_five (h02 : CX_RH02) (h05 : CX_RH05) (h06 : CX_RH06 H)
    (h07 : CX_RH07 A) (h08 : CX_RH08 T) : Native01To08 H A T where
  rh01 := DIRICHLET_TO_RIEMANN h02
  rh02 := h02
  rh03 := by
    intro K _ _ _
    exact h05 K
  rh04 := by
    intro K _ _ _
    exact h05 K
  rh05 := h05
  rh06 := h06
  rh07 := h07
  rh08 := h08

theorem five_iff :
    Native01To08 H A T ↔
      CX_RH02 ∧ CX_RH05 ∧ CX_RH06 H ∧ CX_RH07 A ∧ CX_RH08 T := by
  constructor
  · intro h
    exact ⟨h.rh02, h.rh05, h.rh06, h.rh07, h.rh08⟩
  · rintro ⟨h02, h05, h06, h07, h08⟩
    exact of_five h02 h05 h06 h07 h08

/-- Adapter for an ERH result quantified over all continuations.
The project also requires that a continuation exists for every field. -/
theorem rh05_of_continuations (existsZ : AllDedekindContinuationsExist)
    (line : ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ),
      (DifferentiableOn ℂ Z ({1}ᶜ : Set ℂ) ∧
        ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = (1 : ℝ) / 2) :
    CX_RH05 := by
  intro K _ _
  refine ⟨existsZ K, ?_⟩
  intro f s hs hz
  exact line K f.value ⟨f.holomorphic, f.euler_agreement⟩ s hs.1 hs.2 hz

/-- Optional descent with all three arithmetic providers explicit.
The signed-order conclusion still leaves Artin holomorphy as a separate input. -/
theorem dedekind_iff
    (P : FiniteHeckeDedekindProduct literalDedekindFamily H)
    (B : BrauerOrderSupply H A) (C : CyclotomicFactorizationSupply) :
    Native01To08 H A T ↔
      CX_RH05 ∧ Nonempty H.Object ∧ Nonempty A.Object ∧ CX_RH08 T := by
  constructor
  · intro h
    exact ⟨h.rh05, h.rh06.1, h.rh07.1, h.rh08⟩
  · rintro ⟨h05, hH, hA, h08⟩
    have d := DEDEKIND_DOWNWARDS_CHAIN H A P B C h05
    exact of_five d.dirichlet h05 ⟨hH, d.finiteHecke⟩ ⟨hA, d.artin⟩ h08

end Native01To08

#check Native01To08
#check Native01To08.of_five
#check Native01To08.five_iff
#check Native01To08.rh05_of_continuations
#check Native01To08.dedekind_iff

end TheEndOfRH.LiteratureRH
