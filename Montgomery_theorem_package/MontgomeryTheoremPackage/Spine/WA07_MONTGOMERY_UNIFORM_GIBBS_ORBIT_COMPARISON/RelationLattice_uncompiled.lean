import MontgomeryTheoremPackage.Spine.WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON.Definitions_uncompiled

set_option autoImplicit false
noncomputable section

open scoped BigOperators

namespace MontgomeryTheoremPackage
namespace Spine
namespace WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON

/-- Integer relation among the frequencies of a finite phase packet. -/
def FinitePhasePacket.IntegerRelation
    (P : FinitePhasePacket) (m : Fin P.n → ℤ) : Prop :=
  ∑ i : Fin P.n, (m i : ℝ) * P.frequency i = 0

/-- Total coordinate sum of an integer mode vector. -/
def relationCoordinateSum {n : ℕ} (m : Fin n → ℤ) : ℤ :=
  ∑ i : Fin n, m i

/--
No nontrivial exact integer relation.  This is the finite-packet LI property;
WA07 itself does not require this stronger statement.
-/
def FinitePhasePacket.ExactRelationFree (P : FinitePhasePacket) : Prop :=
  ∀ m : Fin P.n → ℤ,
    P.IntegerRelation m →
    ∀ i, m i = 0

/--
Quarter-phase compatibility for the ordinary positive face.  Every exact
relation has total coordinate sum divisible by four, so the target phase
(-pi/2,...,-pi/2) respects the relation lattice.
-/
def FinitePhasePacket.QuarterPhaseCompatible (P : FinitePhasePacket) : Prop :=
  ∀ m : Fin P.n → ℤ,
    P.IntegerRelation m →
    ∃ k : ℤ, relationCoordinateSum m = 4 * k

theorem FinitePhasePacket.integerRelation_zero (P : FinitePhasePacket) :
    P.IntegerRelation (fun _ => 0) := by
  simp [FinitePhasePacket.IntegerRelation]

theorem FinitePhasePacket.exactRelationFree_implies_quarterCompatible
    (P : FinitePhasePacket) (h : P.ExactRelationFree) :
    P.QuarterPhaseCompatible := by
  intro m hm
  have hz : ∀ i, m i = 0 := h m hm
  refine ⟨0, ?_⟩
  unfold relationCoordinateSum
  simp [hz]

/--
A quantitative exact-relation-free theorem is stronger than needed on the
positive face.  QuarterPhaseCompatible records only the phase character seen
by the ordinary maximizing face.
-/
def FinitePhasePacket.PositiveFaceExactRelationCompatible
    (P : FinitePhasePacket) : Prop :=
  P.QuarterPhaseCompatible

end WA07_MONTGOMERY_UNIFORM_GIBBS_ORBIT_COMPARISON
end Spine
end MontgomeryTheoremPackage
