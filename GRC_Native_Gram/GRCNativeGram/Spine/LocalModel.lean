import BKQRH_OZI.RHRamanujan.Literature.Spine.Definitions
import LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy

/-!
# Local spectral estimates for the all-place GRC interface

The lower bounds test powers of one Weil element and its inverse.
The upper bound expresses the compact part of a local Weil group.
For a Frobenius-semisimple parameter use the Weil restriction with
the SL₂ coordinate set to the identity. At infinite places a central
radial element of modulus 1/2 gives base 2.

A nonspherical model supplies auxiliary eigenvalues. Identification
with every intended local representation remains an explicit input.
-/

set_option autoImplicit false
noncomputable section

namespace GRCNativeGram

open BKQ.RHRamanujan.Literature
open LanglandsAssembly.PoissonLelongTopLevel
open LanglandsAssembly.SoftATierExactPLSIBalancedMomentCompleteness
open LanglandsAssembly.SoftATierExactPLSIBalancedMomentAmplification
open LanglandsAssembly.SoftATierExactPLSISatakeGramEnergy

universe u v w t

theorem RAMANUJAN_GL_IFF_NATIVE_GRAM {V : Type} (S : V → SatakeDatum) :
    RAMANUJAN_GL S ↔ ∀ i, satakeBalancedEnergy (S i) = 0 := by
  unfold RAMANUJAN_GL
  exact forall_congr' fun i =>
    (SATAKE_BALANCED_ENERGY_EQ_ZERO_IFF_RAMANUJAN (S i)).symm

theorem NATIVE_GRAM_IFF_ZERO_LINE (S : SatakeDatum) :
    satakeBalancedEnergy S = 0 ↔
      ∀ z : ℂ, satakeEulerFactor S z = 0 → z.re = 0 :=
  (SATAKE_BALANCED_ENERGY_EQ_ZERO_IFF_RAMANUJAN S).trans
    (SATAKE_EULER_CRITICAL_LINE_IFF_RAMANUJAN S).symm

/-- Two-sided spectral estimates for a local parameter, valid also for
non-tempered parameters. The bounds involve arbitrary powers. -/
structure LocalModel (n : ℕ) where
  S : SatakeDatum
  rank_eq : S.rank = n
  Weil : Type t
  size : Weil → ℝ
  forward : ∀ (j : Fin S.rank) (k : ℕ), ∃ g : Weil,
    ‖S.alpha j‖ ^ k ≤ size g
  backward : ∀ (j : Fin S.rank) (k : ℕ), ∃ g : Weil,
    (‖S.alpha j‖⁻¹) ^ k ≤ size g
  compact_bound : ∃ C : ℝ, 0 < C ∧ ∀ g : Weil,
    ∃ (j : Fin S.rank) (k : ℕ),
      size g ≤ C * max (‖S.alpha j‖ ^ k) ((‖S.alpha j‖⁻¹) ^ k)

def WeilBounded {n : ℕ} (M : LocalModel.{t} n) : Prop :=
  ∃ B : ℝ, ∀ g : M.Weil, M.size g ≤ B

theorem WEIL_BOUNDED_IFF_UNIT_RADII {n : ℕ} (M : LocalModel.{t} n) :
    WeilBounded M ↔ SatakeRamanujan M.S := by
  constructor
  · rintro ⟨B, hB⟩ j
    have hr : 0 < ‖M.S.alpha j‖ := norm_pos_iff.mpr (M.S.alpha_ne_zero j)
    apply le_antisymm
    · by_contra h
      have hx : 1 < ‖M.S.alpha j‖ := lt_of_not_ge h
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B hx
      obtain ⟨g, hg⟩ := M.forward j k
      exact (not_lt_of_ge (hg.trans (hB g))) hk
    · by_contra h
      have hi : 1 < ‖M.S.alpha j‖⁻¹ := (one_lt_inv₀ hr).2 (lt_of_not_ge h)
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt B hi
      obtain ⟨g, hg⟩ := M.backward j k
      exact (not_lt_of_ge (hg.trans (hB g))) hk
  · intro h
    obtain ⟨C, _, hc⟩ := M.compact_bound
    refine ⟨C, ?_⟩
    intro g
    obtain ⟨j, k, hk⟩ := hc g
    simpa only [h j, inv_one, one_pow, max_self, mul_one] using hk

theorem WEIL_BOUNDED_IFF_NATIVE_GRAM {n : ℕ} (M : LocalModel.{t} n) :
    WeilBounded M ↔ satakeBalancedEnergy M.S = 0 :=
  (WEIL_BOUNDED_IFF_UNIT_RADII M).trans
    (SATAKE_BALANCED_ENERGY_EQ_ZERO_IFF_RAMANUJAN M.S).symm

/-- The outstanding representation-theoretic input. Its local statement
is the temperedness criterion of the local Langlands correspondence. -/
structure Realization (A : AutomorphicGRCInterface.{u,v,w}) where
  model : ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ),
    1 ≤ n → A.unitaryCuspidalRep K n → A.place K → LocalModel.{t} n
  local_LLC : ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (hn : 1 ≤ n) (π : A.unitaryCuspidalRep K n) (p : A.place K),
    A.isTempered K n π p ↔ WeilBounded (model K n hn π p)

variable {A : AutomorphicGRCInterface.{u,v,w}}

def NativeGram (R : Realization A) : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (hn : 1 ≤ n) (π : A.unitaryCuspidalRep K n) (p : A.place K),
    satakeBalancedEnergy (R.model K n hn π p).S = 0

end GRCNativeGram
