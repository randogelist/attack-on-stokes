import CollatzNaturalClock.Spine.Scan
import CollatzNaturalClock.Spine.Real
import CollatzNaturalClock.Spine.Upper
import CollatzNaturalClock.Spine.Terminal
import CollatzNaturalClock.Spine.Estimates
import CollatzNaturalClock.Spine.Assemble

namespace CollatzNaturalClock

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- BX108, aggregate part of (228). One integer constant covers both sides. -/
theorem bx108 (h : LocalMass) : IntTarget := by
  obtain ⟨K,N₀,hK,h₀,hl⟩ := lower_bound h
  refine ⟨K+32,N₀,by omega,h₀,?_⟩
  intro N hN
  constructor
  · exact (hl N hN).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega : K ≤ K+32)))
  · exact (upper_explicit N (h₀.trans hN)).trans
      (Nat.mul_le_mul_right _ (by omega : 32 ≤ K+32))

def FiniteTarget : Prop :=
  ∃ K N₀ : ℕ, 1 ≤ K ∧ 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
    N ^ 2 ≤ K * L N * scanCount N ^ 2 ∧ L N * scanCount N ^ 2 ≤ K * N ^ 2

theorem FINITE_CLOCK_IFF : FiniteTarget ↔ RealTarget := by
  simpa only [FiniteTarget, IntTarget, scanCount_eq] using int_iff_real

theorem CLOCK_UPPER (N : ℕ) (hN : 2 ≤ N) :
    L N * scanCount N ^ 2 ≤ 32 * N ^ 2 := by
  rw [scanCount_eq]
  exact upper_explicit N hN

theorem FROM_LOCAL_MASS (h : LocalMass) : RealTarget :=
  int_iff_real.mp (bx108 h)

/-- The only input here is a uniform estimate on finite weighted parity words. -/
theorem FROM_CONTROL (h : BX106.Control) : RealTarget :=
  FROM_LOCAL_MASS (BX106.local_mass h)

theorem COLLATZ_NATURAL_CLOCK (h : BX106.Estimates) : RealTarget :=
  FROM_CONTROL (BX106.control_of_estimates h)

end CollatzNaturalClock
