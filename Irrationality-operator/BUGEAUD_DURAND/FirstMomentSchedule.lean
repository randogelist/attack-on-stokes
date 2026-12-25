import BUGEAUD_DURAND.EarlyEnvelope
import BUGEAUD_DURAND.ArithmeticSchedulePrelean

/-! A purely first-moment cofinal arithmetic sufficient condition for
the lower-bound spine. All quadratic energy assembly is delegated to
the finite identities and geometric operators of B04–B07. -/
namespace BugeaudDurand.FirstMomentSchedule

open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.WeightedFlow
open BugeaudDurand.EarlyEnvelope BugeaudDurand.ArithmeticSchedule

noncomputable section

/-- All unknown data below are literal integer hit magnitudes.
They are explicit arithmetic obligations, not added kernel axioms. -/
structure FirstMomentStage (t u v K₀ C : ℝ) (h Qmin r : ℕ) where
  q : ℕ
  m : ℕ
  b : ℕ
  hq : 0 < q
  shellMin : Qmin ≤ q
  strictDepth : h < m
  depthMin : h+r ≤ m
  earlyDepth : h ≤ b
  fineDepth : b ≤ m
  scale : (3:ℝ)*cylinderRadius m < (2*(q:ℝ))^(-t)
  separated : 8*(2+1)*q^2 < 3^b
  parentPositive : ∀ w : Word h,
    0 < prefixMass (earlyDepth.trans fineDepth) (hitMultiplicity q 2) w
  terminalOccupancy : ∀ w : Word h,
    weight h m u ≤ K₀*(prefixMass (earlyDepth.trans fineDepth)
      (hitMultiplicity q 2) w:ℝ)
  firstMomentCap : ∀ (w : Word h) (k : ℕ) (h1 : h ≤ k) (h2 : k < b),
    ∀ a ∈ extensions h1 w,
      (prefixMass (h2.le.trans fineDepth) (hitMultiplicity q 2) a:ℝ) ≤
        exponentialEnvelope h C v k *
          (prefixMass (earlyDepth.trans fineDepth) (hitMultiplicity q 2) w:ℝ)

def CofinalFirstMoment (t u v K₀ C : ℝ) : Prop :=
  ∀ h Qmin r : ℕ, Nonempty (FirstMomentStage t u v K₀ C h Qmin r)

def firstMomentConstant (u v K₀ C : ℝ) : ℝ :=
  C/(1-(3:ℝ)^(u-v)) + ((2*2+2:ℕ):ℝ)*K₀/(1-(3:ℝ)^(-u))

/-- Every first-moment stage reconstructs the exact original weighted
arithmetic stage, with a uniform explicit constant. -/
def FirstMomentStage.toArithmeticStage {t u v K₀ C : ℝ} {h Qmin r : ℕ}
    (S : FirstMomentStage t u v K₀ C h Qmin r)
    (hu : 0 < u) (hv : u < v) (hC : 0 ≤ C) :
    ArithmeticStage t u (firstMomentConstant u v K₀ C) h Qmin r where
  q := S.q
  m := S.m
  strictDepth := S.strictDepth
  shellMin := S.shellMin
  depthMin := S.depthMin
  scale := S.scale
  localBound := by
    intro w
    exact BD_local_collision_of_exponential_envelope S.earlyDepth S.fineDepth
      w u v K₀ C hu hv hC S.hq S.separated
      (S.parentPositive w) (S.terminalOccupancy w) (S.firstMomentCap w)

/-- B3 can be discharged by two linear arithmetic controls across
cofinal common stages: abundance at terminal scale and a relative
upper bound on early prefix counts. -/
theorem BD_cofinal_occupancy_of_first_moment {t u v K₀ C : ℝ}
    (A : CofinalFirstMoment t u v K₀ C)
    (hu : 0 < u) (hv : u < v) (hC : 0 ≤ C) :
    CofinalOccupancy t u (firstMomentConstant u v K₀ C) := by
  intro h Qmin r
  obtain ⟨S⟩ := A h Qmin r
  exact ⟨S.toArithmeticStage hu hv hC⟩

#print axioms FirstMomentStage.toArithmeticStage
#print axioms BD_cofinal_occupancy_of_first_moment

end
end BugeaudDurand.FirstMomentSchedule
