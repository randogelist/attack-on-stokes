import SCBGoal02.Spine.Drift
import SCBGoal02.Spine.UniformGap
import SCBNativeJoint

/-!
Goal 02. The open comparison uses only the native Galerkin data on the
left and the uniform gap between the two PNorm language classes on the
right. Its equivalence to the target does not establish the comparison.
-/

set_option autoImplicit false
namespace SCBGoal02
open MethbokeAddon.EhrenfestObstruction

def Statement : Prop := SCBGoal01.SCB → PNorm.P ≠ PNorm.NP

theorem frozen_iff : Statement ↔ PNorm.SCBNativeJoint.Complexity := Iff.rfl

/-- At each positive tolerance, one fixed level admits arbitrarily large
cutoffs with drift floor strictly below the language gap plus tolerance. -/
def Comparison : Prop :=
  ∀ (ν : ℝ) (hν : 0 < ν) (a : SmoothDatum) (r : ℝ), 0 < r →
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
      floorAt ν hν a r m n < gap + ε

theorem of_comparison (h : Comparison) : Statement := by
  intro hs he
  obtain ⟨ν, hν, a, r, hr, δ, hδ, hp⟩ := scb_iff_persistent.mp hs
  obtain ⟨m, hm⟩ := h ν hν a r hr δ hδ
  obtain ⟨N, hN⟩ := hp m
  obtain ⟨n, hn, hlt⟩ := hm N
  rw [gap_of_eq he, zero_add] at hlt
  exact (not_lt_of_ge (hN n hn)) hlt

theorem comparison_of_statement (h : Statement) : Comparison := by
  intro ν hν a r hr ε hε
  by_cases he : PNorm.P = PNorm.NP
  · rw [gap_of_eq he, zero_add]
    by_contra hn
    refine h ?_ he
    apply scb_iff_persistent.mpr
    refine ⟨ν, hν, a, r, hr, ε, hε, ?_⟩
    intro m
    by_contra hbad
    apply hn
    refine ⟨m, ?_⟩
    intro N
    by_contra hn'
    apply hbad
    refine ⟨N, ?_⟩
    intro n hle
    exact le_of_not_gt (fun hlt => hn' ⟨n, hle, hlt⟩)
  · rw [gap_of_ne he]
    refine ⟨0, ?_⟩
    intro N
    exact ⟨N, le_rfl, (floor_le_one ν hν a r 0 N).trans_lt
      (lt_add_of_pos_right (1 : ℝ) hε)⟩

theorem main : Comparison ↔ Statement :=
  ⟨of_comparison, comparison_of_statement⟩

theorem joint_iff : Comparison ↔ PNorm.SCBNativeJoint.Statement := by
  constructor
  · intro h hs
    exact ⟨SCBGoal01.main hs, of_comparison h hs⟩
  · intro h
    exact comparison_of_statement (fun hs => (h hs).2)

/-- An alternative sufficient premise using the full NSE conclusion.
No transfer from class equality to regularity is assumed in main. -/
def RegularityTransfer : Prop := PNorm.P = PNorm.NP → SCBGoal01.NSE_global

theorem of_regularity_transfer (h : RegularityTransfer) : Statement :=
  fun hs he => SCBGoal01.main hs (h he)

#check (SCBGoal02.main : Comparison ↔ (SCBGoal01.SCB → PNorm.P ≠ PNorm.NP))
#print axioms SCBGoal02.scb_iff_persistent
#print axioms SCBGoal02.main
#print axioms SCBGoal02.joint_iff
#print axioms SCBGoal02.of_regularity_transfer

end SCBGoal02
