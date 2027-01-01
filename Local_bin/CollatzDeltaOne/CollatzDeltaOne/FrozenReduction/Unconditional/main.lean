import CollatzDeltaOne.FrozenReduction.Unconditional.Spine.Bound
import CollatzDeltaOne.FrozenReduction.Unconditional.Spine.Bands

/-!
Unconditional partial result for the ordinary inclusive density.
The frozen decimal threshold is kept separate in frozen_iff. No
certificate at that stronger threshold is assumed or asserted here.
-/
namespace CollatzDeltaOne.FrozenReduction.Unconditional
open CollatzDeltaOne.Positive.Windows
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 4000

theorem main :
    ∃ δ : ℝ, HasDensity δ ∧
      1 / (10:ℝ)^((10:ℕ)^257645477803412276883) < δ ∧
      ChainBound.bound < RampBound.bound ∧ RampBound.bound ≤ δ ∧ δ ≤ 1 := by
  obtain ⟨δ,hd,_,hu⟩ := Prefix.positive
  have h := RampBound.lower (share_limit hd)
  exact ⟨δ,hd,RampBound.floor_lt.trans_le h,RampBound.gain,h,hu⟩

/-- The same finite-certificate condition as for the frozen target,
at the smaller threshold proved above. Both exponents stay symbolic. -/
theorem native_margin : Margin 1 (10^(10^257645477803412276883 : ℕ)) := by
  obtain ⟨δ,hd,hl,_⟩ := main
  apply (strict_iff (p := 1) (q := 10^(10^257645477803412276883 : ℕ)) (share_limit hd) (pow_pos (by decide : (0:ℕ) < 10) _)).mp
  simpa only [Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using hl

#print axioms main
#print axioms native_margin
#print axioms frozen_iff
end CollatzDeltaOne.FrozenReduction.Unconditional
