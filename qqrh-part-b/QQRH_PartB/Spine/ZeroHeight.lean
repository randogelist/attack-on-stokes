import QQRH_PartB.Spine.EventualMass
import AngularMaster.ZeroFreeSeed

namespace QQRHPrimeRootArithmetic.PartB
open RHRed.Box

theorem lowHeightExclusion : LowHeightExclusion := by
  intro T z hz
  obtain ⟨h0,h1,_,hL⟩ := hz
  apply AngularMaster.actual_xi_zero_one_lt_abs_im
  apply AWPIRH.xi_zero_of_nontrivialZero
  refine ⟨?_,?_,?_⟩
  · simpa only [DirichletCharacter.LFunction_modOne_eq] using hL
  · rintro ⟨n,hn⟩
    have hre := congrArg Complex.re hn
    simp [Complex.mul_re] at hre
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  · intro he
    rw [he,Complex.one_re] at h1
    exact (lt_irrefl _ h1)

theorem partB_without_XiMass (R : TermRounding) (G : PrimeGaussian) :
    CX_this score := by
  have hf := factor16_of_height R lowHeightExclusion G
  exact ⟨⟨jump14,jump14Infinite,⟨fun _ => reflectCap,fun _ => hf⟩⟩,hf⟩

end QQRHPrimeRootArithmetic.PartB
