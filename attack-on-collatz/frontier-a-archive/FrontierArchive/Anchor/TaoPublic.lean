import FrontierArchive.Anchor.TaoDetails

namespace CollatzTaoLog

open Filter
open scoped Topology

/-!
Public theorem sheet for the Tao logarithmic anchor.
All fine work is in Details.lean.
-/

/--
Quantitative moving-barrier form of Tao's logarithmic estimate.
-/
theorem TAO_LOG_ANCHOR :
    ∃ A gamma : ℝ,
      0 < A ∧
      0 < gamma ∧
      ∀ (X Y : ℕ) (I : Set ℕ) (g : ℕ → ℕ),
        2 ≤ X →
        2 ≤ Y →
        (∀ n, n ∈ I → Y ≤ g n) →
        harmonicProb X (uncaptured collatz I g) ≤ taoTail A gamma Y :=
  tao_log_anchor_public

/--
Quantitative Tao estimate expressed directly in restart language.
-/
theorem TAO_RESTART_ANCHOR :
    ∃ A gamma : ℝ,
      0 < A ∧
      0 < gamma ∧
      ∀ (X Y : ℕ) (I : Set ℕ) (g : ℕ → ℕ),
        2 ≤ X →
        2 ≤ Y →
        (∀ n, n ∈ I → Y ≤ g n) →
        harmonicProb X (restartFailure collatz I g) ≤ taoTail A gamma Y :=
  tao_restart_anchor_public

/--
If the common deterministic threshold floor tends to infinity,
restart-failure logarithmic mass tends to zero.
-/
theorem TAO_RESTART_FAILURE_TENDSTO_ZERO
    (I : ℕ → Set ℕ)
    (g : ℕ → ℕ → ℕ)
    (X Y : ℕ → ℕ)
    (hX : ∀ j, 2 ≤ X j)
    (hY : ∀ j, 2 ≤ Y j)
    (hFloor : ∀ j n, n ∈ I j → Y j ≤ g j n)
    (hYTop : Tendsto Y atTop atTop) :
    Tendsto
      (fun j => harmonicProb (X j) (restartFailure collatz (I j) (g j)))
      atTop
      (nhds 0) :=
  tao_restart_failure_tendsto_zero_public
    I g X Y hX hY hFloor hYTop

/--
If the interiors retain uniformly positive logarithmic mass,
the relative logarithmic mass of successful restarts tends to one.
-/
theorem TAO_INTERIOR_CAPTURE
    (I : ℕ → Set ℕ)
    (g : ℕ → ℕ → ℕ)
    (X Y : ℕ → ℕ)
    (eta : ℝ)
    (heta : 0 < eta)
    (hX : ∀ j, 2 ≤ X j)
    (hY : ∀ j, 2 ≤ Y j)
    (hFloor : ∀ j n, n ∈ I j → Y j ≤ g j n)
    (hYTop : Tendsto Y atTop atTop)
    (hInterior : ∀ j, eta ≤ harmonicProb (X j) (I j)) :
    Tendsto
      (fun j =>
        harmonicProb (X j) (restartSuccess collatz (I j) (g j)) /
          harmonicProb (X j) (I j))
      atTop
      (nhds 1) :=
  tao_interior_capture_public
    I g X Y eta heta hX hY hFloor hYTop hInterior

#print axioms TAO_LOG_ANCHOR
#print axioms TAO_RESTART_ANCHOR
#print axioms TAO_RESTART_FAILURE_TENDSTO_ZERO
#print axioms TAO_INTERIOR_CAPTURE

end CollatzTaoLog
