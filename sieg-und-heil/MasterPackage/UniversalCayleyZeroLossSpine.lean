import MasterPackage.ZeroLineSectorGPRib
import LanglandsAssembly.NativeTRCMForwardClosure

set_option autoImplicit false
noncomputable section

open Filter
open scoped BigOperators Topology

namespace MasterPackage.UniversalCayleyZeroLossSpine

open LanglandsAssembly
open LanglandsAssembly.NativeTRCMForwardClosure
open MasterPackage.SectorIdentity
open MasterPackage.GPTraceMomentRib
open MasterPackage.ZeroLineSectorGPRib

/-!
# Native Universal Cayley zero-loss spine

The explicit geometric Cayley construction, not a supplied structural axiom,
is used throughout. The first two characterizations hold for every abstract
admitted completed-L family. The finite-prefix and GP characterizations
additionally require a complete countable presentation of its nontrivial zeros.

The prefix sum is deliberately unnormalized: a single positive defect persists
in every prefix that contains it. No interpolation or other master-sector
provider is assumed. These are equivalences, not a proof of Universal RH.
-/

/-- Native zero loss is exactly Universal RH-plus, with no AX argument. -/
theorem NATIVE_CAYLEY_ZERO_LOSS_IFF_UNIVERSAL_RH
    (U : UniversalCompletedLFamily) :
    UniversalCayleyZeroLoss nativeCayleyIdentityPackage U ↔
      UNIVERSAL_RH_PLUS U :=
  (UNIVERSAL_RH_PLUS_iff_universalCayleyZeroLoss
    nativeCayleyIdentityPackage U).symm

/-- The explicit Cayley step preserves unit energy at every admitted zero. -/
def UniversalCayleyUnitEnergyConservation
    (U : UniversalCompletedLFamily) : Prop :=
  ∀ L : U.Object, ∀ ρ : ℂ, U.nontrivialZero L ρ →
    NativeCayley.scalarEnergy (NativeCayley.cayleyStep ρ.re 1) =
      NativeCayley.scalarEnergy 1

/-- Native scalar energy conservation is exactly the critical-line law. -/
theorem UNIVERSAL_RH_IFF_UNIT_ENERGY_CONSERVATION
    (U : UniversalCompletedLFamily) :
    UNIVERSAL_RH_PLUS U ↔ UniversalCayleyUnitEnergyConservation U := by
  constructor
  · intro h L ρ hρ
    exact (NativeCayley.cayleyStep_unit_saturates_iff_center ρ.re).2
      (h L ρ hρ)
  · intro h L ρ hρ
    exact (NativeCayley.cayleyStep_unit_saturates_iff_center ρ.re).1
      (h L ρ hρ)

/-- Total native Cayley loss in the first N presented zero tasks. -/
def zeroPrefixDefect
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, NativeCayley.cayleyDefect (P.zero j).re

theorem zeroPrefixDefect_nonneg
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U) (N : ℕ) :
    0 ≤ zeroPrefixDefect U P N := by
  unfold zeroPrefixDefect
  exact Finset.sum_nonneg
    (fun j _ => NativeCayley.cayleyDefect_nonneg (P.zero j).re)

/-- A finite prefix cannot cancel a positive constituent defect. -/
theorem constituent_defect_le_prefix
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U) (i N : ℕ) (hi : i < N) :
    NativeCayley.cayleyDefect (P.zero i).re ≤
      zeroPrefixDefect U P N := by
  unfold zeroPrefixDefect
  exact Finset.single_le_sum
    (fun j _ => NativeCayley.cayleyDefect_nonneg (P.zero j).re)
    (Finset.mem_range.mpr hi)

/-- All finite prefix losses vanish exactly on Universal RH-plus. -/
theorem UNIVERSAL_RH_IFF_ALL_PREFIX_LOSSES_ZERO
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U) :
    UNIVERSAL_RH_PLUS U ↔
      ∀ N : ℕ, zeroPrefixDefect U P N = 0 := by
  constructor
  · intro h N
    unfold zeroPrefixDefect
    apply Finset.sum_eq_zero
    intro j _hj
    exact (NativeCayley.cayleyDefect_eq_zero_iff (P.zero j).re).2
      (h (P.object j) (P.zero j) (P.zero_mem j))
  · intro h L ρ hρ
    obtain ⟨i, _hObject, hZero⟩ := P.complete L ρ hρ
    have hle := constituent_defect_le_prefix U P i (i + 1)
      (Nat.lt_succ_self i)
    rw [h (i + 1)] at hle
    have heq : NativeCayley.cayleyDefect (P.zero i).re = 0 :=
      le_antisymm hle (NativeCayley.cayleyDefect_nonneg (P.zero i).re)
    rw [hZero] at heq
    exact (NativeCayley.cayleyDefect_eq_zero_iff ρ.re).1 heq

/-- A single off-line zero forces a persistent positive prefix loss. -/
theorem OFF_LINE_ZERO_FORCES_PERSISTENT_PREFIX_LOSS
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U)
    (L : U.Object) (ρ : ℂ) (hρ : U.nontrivialZero L ρ)
    (hOff : ρ.re ≠ (1 : ℝ) / 2) :
    ∃ i : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ N : ℕ, i < N → δ ≤ zeroPrefixDefect U P N := by
  obtain ⟨i, _hObject, hZero⟩ := P.complete L ρ hρ
  have hne : NativeCayley.cayleyDefect ρ.re ≠ 0 := by
    intro heq
    exact hOff ((NativeCayley.cayleyDefect_eq_zero_iff ρ.re).1 heq)
  have hpos : 0 < NativeCayley.cayleyDefect ρ.re :=
    lt_of_le_of_ne (NativeCayley.cayleyDefect_nonneg ρ.re) (Ne.symm hne)
  refine ⟨i, NativeCayley.cayleyDefect ρ.re, hpos, ?_⟩
  intro N hN
  have hle := constituent_defect_le_prefix U P i N hN
  rw [hZero] at hle
  exact hle

/-- Aggregate loss converges to zero iff every admitted zero is critical. -/
theorem UNIVERSAL_RH_IFF_PREFIX_LOSS_LIMIT
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U) :
    UNIVERSAL_RH_PLUS U ↔
      Tendsto (zeroPrefixDefect U P) atTop (𝓝 (0 : ℝ)) := by
  constructor
  · intro h
    have hz := (UNIVERSAL_RH_IFF_ALL_PREFIX_LOSSES_ZERO U P).1 h
    have hf : zeroPrefixDefect U P = (fun _ : ℕ => (0 : ℝ)) :=
      funext hz
    rw [hf]
    exact tendsto_const_nhds
  · intro h L ρ hρ
    by_contra hOff
    obtain ⟨i, δ, hδ, hpersist⟩ :=
      OFF_LINE_ZERO_FORCES_PERSISTENT_PREFIX_LOSS U P L ρ hρ hOff
    obtain ⟨K, hK⟩ :=
      (Metric.tendsto_atTop.mp h) (δ / 2) (by linarith)
    let N := max K (i + 1)
    have hKN : K ≤ N := le_max_left _ _
    have hiN : i < N :=
      lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_right _ _)
    have hd := hK N hKN
    have hle := hpersist N hiN
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (zeroPrefixDefect_nonneg U P N)] at hd
    linarith

/-- Exact native GP exit, without the other five sectors or Herglotz input. -/
theorem UNIVERSAL_RH_IFF_NATIVE_GP_ZERO_LINE
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U) :
    UNIVERSAL_RH_PLUS U ↔
      GPTraceMomentAt
        (zeroLineTraceData nativeCayleyIdentityPackage U P) .zeroLine :=
  (NATIVE_CAYLEY_ZERO_LOSS_IFF_UNIVERSAL_RH U).symm.trans
    (ZERO_LINE_SECTOR_IFF_TRACE nativeCayleyIdentityPackage U P)

/-- Scalar aggregate loss and the coordinate GP criterion are equivalent. -/
theorem NATIVE_GP_ZERO_LINE_IFF_PREFIX_LOSS_LIMIT
    (U : UniversalCompletedLFamily)
    (P : ZeroLineTaskPresentation U) :
    GPTraceMomentAt
        (zeroLineTraceData nativeCayleyIdentityPackage U P) .zeroLine ↔
      Tendsto (zeroPrefixDefect U P) atTop (𝓝 (0 : ℝ)) :=
  (UNIVERSAL_RH_IFF_NATIVE_GP_ZERO_LINE U P).symm.trans
    (UNIVERSAL_RH_IFF_PREFIX_LOSS_LIMIT U P)

end MasterPackage.UniversalCayleyZeroLossSpine

#print axioms MasterPackage.UniversalCayleyZeroLossSpine.NATIVE_CAYLEY_ZERO_LOSS_IFF_UNIVERSAL_RH
#print axioms MasterPackage.UniversalCayleyZeroLossSpine.UNIVERSAL_RH_IFF_UNIT_ENERGY_CONSERVATION
#print axioms MasterPackage.UniversalCayleyZeroLossSpine.UNIVERSAL_RH_IFF_ALL_PREFIX_LOSSES_ZERO
#print axioms MasterPackage.UniversalCayleyZeroLossSpine.OFF_LINE_ZERO_FORCES_PERSISTENT_PREFIX_LOSS
#print axioms MasterPackage.UniversalCayleyZeroLossSpine.UNIVERSAL_RH_IFF_PREFIX_LOSS_LIMIT
#print axioms MasterPackage.UniversalCayleyZeroLossSpine.NATIVE_GP_ZERO_LINE_IFF_PREFIX_LOSS_LIMIT
