import SingularClosure.ChannelProjection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Basic

/-! The six labels separate complex Fourier components by the vanishing
of the first and third frequencies and by the component index. -/

set_option autoImplicit false
set_option Elab.async true

open scoped BigOperators

noncomputable section

namespace SingularClosure

abbrev Frequency := Fin 3 → ℤ
abbrev FourierCoeff := Frequency → Fin 3 → ℂ

/-- The unique channel containing a frequency/component pair. -/
def channelOf (k : Frequency) (c : Fin 3) : Fin 6 :=
  if k 2 = 0 then
    if c = 2 then
      if k 0 = 0 then 2 else 3
    else
      if k 0 = 0 then 0 else 1
  else
    if k 0 = 0 then 4 else 5

/-- The six concrete diagonal Fourier projections. -/
def spectralChannel (A : Fin 6) (a : FourierCoeff) : FourierCoeff :=
  fun k c => if channelOf k c = A then a k c else 0

def SpectralMeanZero (a : FourierCoeff) : Prop :=
  ∀ c, a 0 c = 0

def SpectralSolenoidal (a : FourierCoeff) : Prop :=
  ∀ k, ∑ c : Fin 3, (k c : ℂ) * a k c = 0

def SpectralReality (a : FourierCoeff) : Prop :=
  ∀ k c, a (-k) c = star (a k c)

/-- Scalar Fourier multipliers include derivatives, heat flow and cutoffs. -/
def spectralMultiplier (m : Frequency → ℂ) (a : FourierCoeff) : FourierCoeff :=
  fun k c => m k * a k c

theorem spectralChannel_sum_apply (a : FourierCoeff) (k : Frequency) (c : Fin 3) :
    ∑ A : Fin 6, spectralChannel A a k c = a k c := by
  rw [Fin.sum_univ_def]
  simpa only [ChannelProjection.select, spectralChannel, List.mem_finRange, if_true] using
    ChannelProjection.sum_select (channelOf k c) (a k c) (List.finRange 6) (List.nodup_finRange 6)

theorem spectralChannel_sum (a : FourierCoeff) :
    ∑ A : Fin 6, spectralChannel A a = a := by
  funext k c
  simpa only [Finset.sum_apply] using spectralChannel_sum_apply a k c

theorem spectralChannel_idempotent (A : Fin 6) (a : FourierCoeff) :
    spectralChannel A (spectralChannel A a) = spectralChannel A a := by
  funext k c
  exact ChannelProjection.idempotent (channelOf k c) A (a k c)

theorem spectralChannel_disjoint (A B : Fin 6) (hAB : A ≠ B)
    (a : FourierCoeff) :
    spectralChannel A (spectralChannel B a) = 0 := by
  funext k c
  exact ChannelProjection.disjoint (channelOf k c) hAB (a k c)

theorem spectralChannel_add (A : Fin 6) (a b : FourierCoeff) :
    spectralChannel A (a + b) = spectralChannel A a + spectralChannel A b := by
  funext k c
  exact ChannelProjection.map₂ (· + · : ℂ → ℂ → ℂ) (add_zero 0) (channelOf k c) A (a k c) (b k c)

theorem spectralChannel_smul (A : Fin 6) (z : ℂ) (a : FourierCoeff) :
    spectralChannel A (z • a) = z • spectralChannel A a := by
  funext k c
  exact ChannelProjection.map (z • · : ℂ → ℂ) (smul_zero z) (channelOf k c) A (a k c)

theorem spectralChannel_commutes_multiplier (A : Fin 6)
    (m : Frequency → ℂ) (a : FourierCoeff) :
    spectralChannel A (spectralMultiplier m a) =
      spectralMultiplier m (spectralChannel A a) := by
  funext k c
  exact ChannelProjection.map (m k * ·) (mul_zero _) (channelOf k c) A (a k c)

theorem spectralChannel_selfAdjoint_component (A : Fin 6)
    (a b : FourierCoeff) (k : Frequency) (c : Fin 3) :
    star (spectralChannel A a k c) * b k c =
      star (a k c) * spectralChannel A b k c := by
  exact ChannelProjection.pairing (fun x y : ℂ => star x * y)
    (fun y => by rw [star_zero, zero_mul]) (fun x => mul_zero _) (channelOf k c) A (a k c) (b k c)

theorem spectralChannel_selfAdjoint_frequency (A : Fin 6)
    (a b : FourierCoeff) (k : Frequency) :
    (∑ c : Fin 3, star (spectralChannel A a k c) * b k c) =
      ∑ c : Fin 3, star (a k c) * spectralChannel A b k c := by
  exact Finset.sum_congr rfl fun c _ => spectralChannel_selfAdjoint_component A a b k c

theorem spectralChannel_orthogonal_component (A B : Fin 6) (hAB : A ≠ B)
    (a b : FourierCoeff) (k : Frequency) (c : Fin 3) :
    star (spectralChannel A a k c) * spectralChannel B b k c = 0 := by
  rw [spectralChannel_selfAdjoint_component, spectralChannel_disjoint A B hAB]
  exact mul_zero _

theorem spectralChannel_orthogonal_frequency (A B : Fin 6) (hAB : A ≠ B)
    (a b : FourierCoeff) (k : Frequency) :
    (∑ c : Fin 3, star (spectralChannel A a k c) * spectralChannel B b k c) = 0 := by
  exact Finset.sum_eq_zero fun c _ => spectralChannel_orthogonal_component A B hAB a b k c

theorem spectralChannel_preserves_meanZero (A : Fin 6)
    {a : FourierCoeff} (ha : SpectralMeanZero a) :
    SpectralMeanZero (spectralChannel A a) := by
  intro c
  simp [spectralChannel, ha c]

theorem channelOf_neg (k : Frequency) (c : Fin 3) :
    channelOf (-k) c = channelOf k c := by
  simp [channelOf]

theorem spectralChannel_preserves_reality (A : Fin 6)
    {a : FourierCoeff} (ha : SpectralReality a) :
    SpectralReality (spectralChannel A a) := by
  intro k c
  change ChannelProjection.select (channelOf (-k) c) A (a (-k) c) =
    star (ChannelProjection.select (channelOf k c) A (a k c))
  rw [channelOf_neg, ha k c]
  exact ChannelProjection.map (star : ℂ → ℂ) (star_zero _) (channelOf k c) A (a k c)

theorem spectralChannel_preserves_solenoidal (A : Fin 6)
    {a : FourierCoeff} (ha : SpectralSolenoidal a) :
    SpectralSolenoidal (spectralChannel A a) := by
  intro k
  have component (c : Fin 3) : (k c : ℂ) * spectralChannel A a k c =
      ChannelProjection.select (channelOf k 0) A ((k c : ℂ) * a k c) := by
    by_cases hz : k c = 0
    · simp [hz, ChannelProjection.select]
    · have label : channelOf k c = channelOf k 0 := by
        by_cases h₂ : k 2 = 0
        · have hc : c ≠ 2 := fun he => hz (he ▸ h₂)
          simp [channelOf, h₂, hc]
        · simp [channelOf, h₂]
      change (k c : ℂ) * ChannelProjection.select (channelOf k c) A (a k c) = _
      rw [label, ChannelProjection.map ((k c : ℂ) * ·) (mul_zero _)]
  simp_rw [component]
  by_cases h : channelOf k 0 = A <;> simp [ChannelProjection.select, h, ha k]

theorem SIX_CHANNEL_SPECTRAL_PROJECTIONS :
    (∀ a : FourierCoeff, (∑ A : Fin 6, spectralChannel A a) = a) ∧
    (∀ (A : Fin 6) (a : FourierCoeff),
      spectralChannel A (spectralChannel A a) = spectralChannel A a) ∧
    (∀ (A B : Fin 6), A ≠ B → ∀ a : FourierCoeff,
      spectralChannel A (spectralChannel B a) = 0) := by
  exact ⟨spectralChannel_sum, spectralChannel_idempotent, spectralChannel_disjoint⟩

end SingularClosure
