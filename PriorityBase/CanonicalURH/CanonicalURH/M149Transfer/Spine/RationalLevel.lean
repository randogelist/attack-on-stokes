import CanonicalURH.M149Transfer.Spine.RationalInverse

/-! Exact finite predicates for an accepted level and for a rejected level.
The numerical comparisons and all entries in the certificates are rational. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer.Rational176
variable {L : ℕ} (T : Rounded L) (k : ℕ)

/-- Certificate checker for a whole grid, using one inverse. -/
def checkPass (C : InverseTable L) : Bool :=
  decide ((∀ i j, applyQ T k (C i) j = basis i j) ∧
          ∀ p ∈ gridCodes176 k, radius k p ^ (2*L) ≤ reading k C p)

/-- A failure certificate only needs one column at one admissible point. -/
def checkFail (p : ℤ × ℤ) (u : Gaussian176 L) : Bool :=
  decide (p ∈ gridCodes176 k ∧
          (∀ i, applyQ T k u i = column L (point k p) i) ∧
          (evaluate u (point k p)).1 < radius k p ^ (2*L))

def Pass : Prop := ∃ C : InverseTable L, checkPass T k C = true

def Fail : Prop := ∃ p : ℤ × ℤ, ∃ u : Gaussian176 L, checkFail T k p u = true

theorem checkPass_spec (C : InverseTable L) :
    checkPass T k C = true ↔ IsInverse T k C ∧
      ∀ p ∈ gridCodes176 k, radius k p ^ (2*L) ≤ reading k C p := by
  rw [checkPass,decide_eq_true_eq]
  exact ⟨fun h => ⟨fun i => funext (h.1 i),h.2⟩,
    fun h => ⟨fun i j => congrFun (h.1 i) j,h.2⟩⟩

theorem checkFail_spec (p : ℤ × ℤ) (u : Gaussian176 L) :
    checkFail T k p u = true ↔ p ∈ gridCodes176 k ∧
      applyQ T k u = column L (point k p) ∧
      (evaluate u (point k p)).1 < radius k p ^ (2*L) := by
  rw [checkFail,decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,funext h.2.1,h.2.2⟩,
    fun h => ⟨h.1,fun i => congrFun h.2.1 i,h.2.2⟩⟩

theorem pass_iff_score : Pass T k ↔ T.toBlocks.score176 k ≤ 1 := by
  rw [T.toBlocks.score176_finite]
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨hC,hp⟩ := (checkPass_spec T k C).mp h
    exact fun p hm => (point_iff T k hC p).mp (hp p hm)
  · intro h
    obtain ⟨C,hC⟩ := (inverse_unique T k).exists
    exact ⟨C,(checkPass_spec T k C).mpr
      ⟨hC,fun p hm => (point_iff T k hC p).mpr (h p hm)⟩⟩

theorem fail_iff_not_pass : Fail T k ↔ ¬ Pass T k := by
  constructor
  · rintro ⟨p,u,hu⟩ ⟨C,h⟩
    obtain ⟨hp,he,hlt⟩ := (checkFail_spec T k p u).mp hu
    obtain ⟨hC,hb⟩ := (checkPass_spec T k C).mp h
    have hu' : u = combine C (column L (point k p)) := by
      apply linearQ_injective T k
      exact he.trans (combine_solves T k hC _).symm
    rw [hu'] at hlt
    exact (not_le_of_gt hlt) (hb p hp)
  · intro h
    obtain ⟨C,hC⟩ := (inverse_unique T k).exists
    have hbad : ∃ p ∈ gridCodes176 k, reading k C p < radius k p ^ (2*L) := by
      by_contra hn
      exact h ⟨C,(checkPass_spec T k C).mpr
        ⟨hC,fun p hp => le_of_not_gt (fun hl => hn ⟨p,hp,hl⟩)⟩⟩
    obtain ⟨p,hp,hl⟩ := hbad
    refine ⟨p,combine C (column L (point k p)),(checkFail_spec T k _ _).mpr ?_⟩
    exact ⟨hp,combine_solves T k hC _,hl⟩

theorem fail_iff_score : Fail T k ↔ 1 < T.toBlocks.score176 k := by
  rw [fail_iff_not_pass,pass_iff_score,not_le]

theorem pass_or_fail : Pass T k ∨ Fail T k := by
  rw [fail_iff_not_pass]
  exact Classical.em _

/-- Rational coefficients suffice in the homogeneous formulation.
This implication uses the exact rational solve, including the boundary case. -/
theorem point_iff_gaussian (p : ℤ × ℤ) :
    T.toBlocks.value176 k (gridPoint176 k p) ≤ 1 ↔
      ∃ u : Gaussian176 L, peval (gaussian176 u) (gridPoint176 k p) ≠ 0 ∧
        margin (gridPoint176 k p) ^ (2*L) * T.toBlocks.cost176 k (gaussian176 u) ≤
          ‖peval (gaussian176 u) (gridPoint176 k p)‖^2 := by
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (solveQ_unique T k (column L (point k p))).exists
    refine ⟨u,?_⟩
    rw [solveQ_embed T k _ u hu,gauss_point]
    exact T.toBlocks.solve176_homogeneous k _ h
  · rintro ⟨u,hu⟩
    exact (T.toBlocks.value176_le_iff_vector k _).mpr ⟨gaussian176 u,hu⟩

end UniversalRHTransfer.Rational176
end
