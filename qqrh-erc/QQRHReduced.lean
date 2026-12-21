import QQRH_PartB.main
import RHMaster.QQRHClosure

/-!
Cached comparison leaf. Keep the four propositions and the actual Part B
theorem. The cofinal witness uses the RH theorem from the project cap,
independently of the frozen equivalence. The original, direct cap-to-wedge
argument remains in QQRH_PartA.Spine.CapWedge.
-/

set_option autoImplicit false

namespace QQRHPrimeRootArithmetic.Reduced

/-- Only right-strip points need a witness slope. The first premise is
    redundant in this direction, just as in the original Part A. -/
theorem partA (K : ℕ → ℕ) :
    CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis) := by
  intro _ slopes
  apply RHNative.riemannHypothesis_of_zeroFreeRightStrip
  intro s hs h₁
  have hd : 0 < |s.re - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hs.ne')
  obtain ⟨m, hm, hw⟩ := slopes ((|s.im| + 1) / |s.re - 1 / 2|)
    (div_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos) hd)
  have h₀ : 0 < s.re := (half_pos (show (0 : ℝ) < 1 from one_pos)).trans hs
  exact hw s h₀ h₁ ((lt_add_of_pos_right _ one_pos).trans_le ((div_le_iff₀ hd).mp hm))

theorem cofinal : RHMaster.CofinalSlopeQQRH :=
  RHMaster.cofinalSlopeQQRH_of_all (RHMaster.allSlopeQQRH_of_rh PartB.reflectCap)

theorem partAB : _root_.RiemannHypothesis :=
  partA PartB.score PartB.partB cofinal

theorem unified :
    (∀ K : ℕ → ℕ, CX_this K → (RHMaster.CofinalSlopeQQRH → _root_.RiemannHypothesis)) ∧
    CX_this PartB.score ∧
    RHMaster.CofinalSlopeQQRH ∧
    _root_.RiemannHypothesis :=
  ⟨partA, PartB.partB, cofinal, partAB⟩

end QQRHPrimeRootArithmetic.Reduced

#check QQRHPrimeRootArithmetic.Reduced.partAB
#check QQRHPrimeRootArithmetic.Reduced.unified
#print axioms QQRHPrimeRootArithmetic.Reduced.unified
