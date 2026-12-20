import QQRH_PartB.Spine.Rounding

namespace QQRHPrimeRootArithmetic.PartB.Enclosure
noncomputable section

open Filter Topology

/-- An interval certificate for a real number. -/
def Encloses (a : Bounds) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)

/-- Every returned interval is sound, including the early ones.
    At all sufficiently high precisions an interval is returned
    and both endpoints tend to the exact value. -/
structure Tracks (f : ℕ → Option Bounds) (x : ℝ) : Prop where
  sound : ∀ l : ℕ, 0 < l → ∀ a : Bounds, f l = some a → Encloses a x
  converges : ∃ a : ℕ → Bounds, (∀ᶠ l in atTop, f l = some (a l)) ∧
    Tendsto (fun l => ((a l).lo : ℝ)) atTop (𝓝 x) ∧
    Tendsto (fun l => ((a l).hi : ℝ)) atTop (𝓝 x)

end
end QQRHPrimeRootArithmetic.PartB.Enclosure
