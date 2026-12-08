import LanglandsAssembly.DedekindGrandRHBridge
import LanglandsAssembly.UniversalGrandRHBridge

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MasterPackage.UniversalCayleyArtinOrderBridge

open LanglandsAssembly

/-!
# Heilbronn--Stark order transport: Dedekind to finite-image Artin

Classical source: the Heilbronn--Stark inequality for orders of Artin
L-functions, as recalled in "On holomorphy and non-vanishing of Artin
L-functions", DOI 10.1007/s00605-025-02060-7.

This module proves the finite Parseval-to-order inequality and its exact
zero-cover consequence. Actual Galois-group character tables, restriction
identities, Artin local orders, and the Dedekind identification are explicit
realization/supply obligations. It is not a native formalization of all of
Artin induction, class field theory or the Heilbronn--Stark theorem.

No identification of general automorphic L-functions with finite-image
Artin L-functions is asserted.
-/

/-- An abstract finite character-energy certificate. In the classical
realization, mass is uniform on the finite Galois group, energy is the
squared modulus of the Heilbronn character, and the coefficients are
the signed local orders of the irreducible Artin L-functions. -/
structure HeilbronnFiniteEnergy
    (characters : Finset ℕ) (orders : ℕ → ℤ) (topOrder : ℤ) where
  groupElements : Finset ℕ
  mass : ℕ → ℝ
  energy : ℕ → ℝ
  mass_nonneg : ∀ g ∈ groupElements, 0 ≤ mass g
  mass_one : (∑ g ∈ groupElements, mass g) = 1
  energy_le : ∀ g ∈ groupElements, energy g ≤ (topOrder : ℝ) ^ 2
  parseval :
    (∑ i ∈ characters, (orders i : ℝ) ^ 2) =
      ∑ g ∈ groupElements, mass g * energy g

/-- Parseval and the pointwise character bound imply the Stark inequality. -/
theorem HEILBRONN_FINITE_ENERGY_TO_STARK
    (characters : Finset ℕ) (orders : ℕ → ℤ) (topOrder : ℤ)
    (C : HeilbronnFiniteEnergy characters orders topOrder) :
    (∑ i ∈ characters, (orders i : ℝ) ^ 2) ≤ (topOrder : ℝ) ^ 2 := by
  calc
    (∑ i ∈ characters, (orders i : ℝ) ^ 2) =
        ∑ g ∈ C.groupElements, C.mass g * C.energy g := C.parseval
    _ ≤ ∑ g ∈ C.groupElements, C.mass g * (topOrder : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro g hg
      exact mul_le_mul_of_nonneg_left (C.energy_le g hg)
        (C.mass_nonneg g hg)
    _ = (topOrder : ℝ) ^ 2 := by
      rw [← Finset.sum_mul, C.mass_one, one_mul]

/-- Every single order is controlled, including when other orders are negative. -/
theorem STARK_SINGLE_ORDER_SQUARE_LE
    (characters : Finset ℕ) (orders : ℕ → ℤ) (topOrder : ℤ)
    (i : ℕ) (hi : i ∈ characters)
    (h : (∑ j ∈ characters, (orders j : ℝ) ^ 2) ≤ (topOrder : ℝ) ^ 2) :
    (orders i : ℝ) ^ 2 ≤ (topOrder : ℝ) ^ 2 := by
  have hs : (orders i : ℝ) ^ 2 ≤
      ∑ j ∈ characters, (orders j : ℝ) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (orders j : ℝ)) hi
  exact hs.trans h

/-- A nonzero Artin local order forces a nonzero top Dedekind order. -/
theorem STARK_NONZERO_ARTIN_ORDER_FORCES_TOP_ORDER
    (characters : Finset ℕ) (orders : ℕ → ℤ) (topOrder : ℤ)
    (i : ℕ) (hi : i ∈ characters)
    (h : (∑ j ∈ characters, (orders j : ℝ) ^ 2) ≤ (topOrder : ℝ) ^ 2)
    (hne : orders i ≠ 0) : topOrder ≠ 0 := by
  intro hz
  have hs := STARK_SINGLE_ORDER_SQUARE_LE characters orders topOrder i hi h
  have hle : (orders i : ℝ) ^ 2 ≤ 0 := by
    simpa [hz] using hs
  have heq : (orders i : ℝ) ^ 2 = 0 :=
    le_antisymm hle (sq_nonneg (orders i : ℝ))
  have hcast : (orders i : ℝ) ≠ 0 := by
    exact_mod_cast hne
  exact (pow_ne_zero 2 hcast) heq

/-- Every signed Artin order vanishes if the top order is zero. -/
theorem STARK_TOP_ORDER_ZERO_FORCES_ALL_ORDERS_ZERO
    (characters : Finset ℕ) (orders : ℕ → ℤ) (topOrder : ℤ)
    (h : (∑ j ∈ characters, (orders j : ℝ) ^ 2) ≤ (topOrder : ℝ) ^ 2)
    (hz : topOrder = 0) :
    ∀ i ∈ characters, orders i = 0 := by
  intro i hi
  by_contra hn
  exact (STARK_NONZERO_ARTIN_ORDER_FORCES_TOP_ORDER
    characters orders topOrder i hi h hn) hz

/-- Actual order carriers must be supplied by the analytic Artin/Dedekind
realization. Dedekind zeta is holomorphic in the open critical strip, so
a nonzero order there represents a nontrivial zero, not a pole. -/
structure ArtinOrderRealization
    (K : DedekindFamily) (A : UniversalCompletedLFamily) where
  artinOrder : A.Object → ℂ → ℤ
  dedekindOrder : K.Field → ℂ → ℤ
  artin_zero_in_strip :
    ∀ L ρ, A.nontrivialZero L ρ → 0 < ρ.re ∧ ρ.re < 1
  artin_zero_order_ne :
    ∀ L ρ, A.nontrivialZero L ρ → artinOrder L ρ ≠ 0
  dedekind_order_ne_is_zero :
    ∀ M ρ, 0 < ρ.re → ρ.re < 1 → dedekindOrder M ρ ≠ 0 →
      K.nontrivialZero M ρ

/-- The arithmetic supply: one finite character set with its actual local
orders and a matching top-field order, for each admitted Artin zero. -/
def StarkOrderSupply
    (K : DedekindFamily) (A : UniversalCompletedLFamily)
    (O : ArtinOrderRealization K A) : Prop :=
  ∀ L ρ, A.nontrivialZero L ρ →
    ∃ (M : K.Field) (characters : Finset ℕ) (orders : ℕ → ℤ) (i : ℕ),
      i ∈ characters ∧ orders i = O.artinOrder L ρ ∧
        (∑ j ∈ characters, (orders j : ℝ) ^ 2) ≤
          (O.dedekindOrder M ρ : ℝ) ^ 2

/-- More primitive realization route through finite character energy. -/
def HeilbronnEnergySupply
    (K : DedekindFamily) (A : UniversalCompletedLFamily)
    (O : ArtinOrderRealization K A) : Prop :=
  ∀ L ρ, A.nontrivialZero L ρ →
    ∃ (M : K.Field) (characters : Finset ℕ) (orders : ℕ → ℤ) (i : ℕ),
      i ∈ characters ∧ orders i = O.artinOrder L ρ ∧
        Nonempty (HeilbronnFiniteEnergy characters orders
          (O.dedekindOrder M ρ))

/-- The finite energy route supplies the precise order comparison. -/
theorem STARK_ORDER_SUPPLY_OF_HEILBRONN_ENERGY
    (K : DedekindFamily) (A : UniversalCompletedLFamily)
    (O : ArtinOrderRealization K A)
    (h : HeilbronnEnergySupply K A O) :
    StarkOrderSupply K A O := by
  intro L ρ hρ
  obtain ⟨M, characters, orders, i, hi, heq, ⟨C⟩⟩ := h L ρ hρ
  exact ⟨M, characters, orders, i, hi, heq,
    HEILBRONN_FINITE_ENERGY_TO_STARK characters orders
      (O.dedekindOrder M ρ) C⟩

/-- Every Artin zero is a genuine Dedekind zero at the same complex point. -/
def DedekindArtinZeroCover
    (K : DedekindFamily) (A : UniversalCompletedLFamily) : Prop :=
  ∀ L ρ, A.nontrivialZero L ρ → ∃ M : K.Field, K.nontrivialZero M ρ

theorem DEDEKIND_ARTIN_ZERO_COVER_OF_STARK
    (K : DedekindFamily) (A : UniversalCompletedLFamily)
    (O : ArtinOrderRealization K A)
    (h : StarkOrderSupply K A O) :
    DedekindArtinZeroCover K A := by
  intro L ρ hρ
  obtain ⟨M, characters, orders, i, hi, heq, hs⟩ := h L ρ hρ
  have hn : orders i ≠ 0 := by
    rw [heq]
    exact O.artin_zero_order_ne L ρ hρ
  have htop : O.dedekindOrder M ρ ≠ 0 :=
    STARK_NONZERO_ARTIN_ORDER_FORCES_TOP_ORDER characters orders
      (O.dedekindOrder M ρ) i hi hs hn
  obtain ⟨hleft, hright⟩ := O.artin_zero_in_strip L ρ hρ
  exact ⟨M, O.dedekind_order_ne_is_zero M ρ hleft hright htop⟩

/-- The classical Dedekind-to-Artin receiving theorem. -/
theorem DEDEKIND_RH_TO_ARTIN_RH_OF_STARK
    (K : DedekindFamily) (A : UniversalCompletedLFamily)
    (O : ArtinOrderRealization K A)
    (h : StarkOrderSupply K A O)
    (hK : DEDEKIND_RH K) : UNIVERSAL_RH_PLUS A := by
  intro L ρ hρ
  obtain ⟨M, hM⟩ := DEDEKIND_ARTIN_ZERO_COVER_OF_STARK K A O h L ρ hρ
  exact hK M ρ hM

/-- The same cover transports Cayley zero loss for any exact identity package. -/
theorem DEDEKIND_CAYLEY_LOSS_TO_ARTIN_CAYLEY_LOSS
    (C : ATierGrandRHStructural.IdentityPackage)
    (K : DedekindFamily) (A : UniversalCompletedLFamily)
    (O : ArtinOrderRealization K A)
    (h : StarkOrderSupply K A O)
    (hK : DedekindCayleyZeroLoss C K) :
    UniversalCayleyZeroLoss C A := by
  intro L ρ hρ
  obtain ⟨M, hM⟩ := DEDEKIND_ARTIN_ZERO_COVER_OF_STARK K A O h L ρ hρ
  exact hK M ρ hM

/-- An additional genuine zero-preserving Artin cover is needed to extend
the theorem beyond finite-image Artin L-functions. -/
def ArtinUniversalZeroCover
    (A U : UniversalCompletedLFamily) : Prop :=
  ∀ L ρ, U.nontrivialZero L ρ → ∃ M : A.Object, A.nontrivialZero M ρ

theorem DEDEKIND_RH_TO_UNIVERSAL_RH_OF_STARK_AND_ARTIN_COVER
    (K : DedekindFamily) (A U : UniversalCompletedLFamily)
    (O : ArtinOrderRealization K A)
    (h : StarkOrderSupply K A O)
    (cover : ArtinUniversalZeroCover A U)
    (hK : DEDEKIND_RH K) : UNIVERSAL_RH_PLUS U := by
  have hA := DEDEKIND_RH_TO_ARTIN_RH_OF_STARK K A O h hK
  intro L ρ hρ
  obtain ⟨M, hM⟩ := cover L ρ hρ
  exact hA M ρ hM

end MasterPackage.UniversalCayleyArtinOrderBridge

#print axioms MasterPackage.UniversalCayleyArtinOrderBridge.HEILBRONN_FINITE_ENERGY_TO_STARK
#print axioms MasterPackage.UniversalCayleyArtinOrderBridge.DEDEKIND_ARTIN_ZERO_COVER_OF_STARK
#print axioms MasterPackage.UniversalCayleyArtinOrderBridge.DEDEKIND_RH_TO_ARTIN_RH_OF_STARK
#print axioms MasterPackage.UniversalCayleyArtinOrderBridge.DEDEKIND_RH_TO_UNIVERSAL_RH_OF_STARK_AND_ARTIN_COVER
