import RoyalCourtHistory.Spine.History

/-! Equations (178)–(182) and (187)–(188). Comparisons use all RK maps. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

variable {p : Set Orbit} {L M : Point}

def seqLift (b : Ladder p) (L : Point) (x : ℕ → Orbit) : Orbit :=
  sumType L (fun n => prod (x n) (b.d n))

def liftType (b : Ladder p) (L : Point) (x : Orbit) : Orbit :=
  seqLift b L (fun _ => x)

theorem lift_history (b : Ladder p) (hl : WeakP L) (x : ℕ → Orbit) :
    Realizes p (seqLift b L x) := sum_history hl b.toSeed x

theorem row_bound (b : Ladder p) (hl : WeakP L) {x : ℕ → Orbit} (hx : Monotone x)
    (j : ℕ) : prod (x j) (b.d j) ≤ seqLift b L x := by
  apply sum_lower
  refine L.mono (hl.free j) ?_
  intro n hn
  exact prod_mono (hx (le_of_lt hn)) (b.increasing.monotone (le_of_lt hn))

theorem lift_bound (b : Ladder p) (hl : WeakP L) (x : Orbit) (j : ℕ) :
    prod x (b.d j) ≤ liftType b L x :=
  row_bound b hl (x := fun _ => x) (fun _ _ _ => le_rfl) j

theorem lift_strict (b : Ladder p) (hl : WeakP L) (x : Orbit) :
    x < liftType b L x := by
  have hh : prod x (cls b.mark) ≤ prod x (b.d 0) := prod_mono le_rfl (b.above 0)
  exact lt_of_lt_of_le (prod_lt_of_free x b.free) (hh.trans (lift_bound b hl x 0))

theorem seq_compare (b : Ladder p) (hl : WeakP L) (hm : M = L ∨ ¬ RK L M)
    (x y : ℕ → Orbit) :
    seqLift b L x ≤ seqLift b M y ↔
      (M = L ∧ M.large (fun n => x n ≤ y n)) ∨
      M.large (fun n => seqLift b L x ≤ prod (y n) (b.d n)) := by
  unfold seqLift
  rw [compare_sum hl hm]
  constructor
  · rintro (⟨he,h⟩ | h)
    · exact Or.inl ⟨he,M.mono h (fun _ hi => cancel_right hi)⟩
    · exact Or.inr h
  · rintro (⟨he,h⟩ | h)
    · exact Or.inl ⟨he,M.mono h (fun _ hi => prod_mono hi le_rfl)⟩
    · exact Or.inr h

/-- Only the sequence on the smaller side needs to be nondecreasing. -/
theorem seq_iff (b : Ladder p) (hl : WeakP L) {x : ℕ → Orbit} (hx : Monotone x)
    (y : ℕ → Orbit) :
    seqLift b L x ≤ seqLift b L y ↔ L.large (fun i => x i ≤ y i) := by
  rw [seq_compare b hl (Or.inl rfl) x y]
  constructor
  · rintro (⟨_,h⟩ | h)
    · exact h
    · exact L.mono h (fun i hi => cancel_right ((row_bound b hl hx i).trans hi))
  · exact fun h => Or.inl ⟨rfl,h⟩

theorem lift_iff (b : Ladder p) (hl : WeakP L) (x y : Orbit) :
    liftType b L x ≤ liftType b L y ↔ x ≤ y :=
  (seq_iff b hl (x := fun _ => x) (fun _ _ _ => le_rfl) (fun _ => y)).trans
    (L.const_iff (x ≤ y))

def embedding (b : Ladder p) (hl : WeakP L) : Orbit ↪o Orbit where
  toFun := liftType b L
  inj' := by
    intro x y he
    exact le_antisymm ((lift_iff b hl x y).mp he.le) ((lift_iff b hl y x).mp he.ge)
  map_rel_iff' := by
    intro x y
    exact lift_iff b hl x y

theorem cross_iff (b : Ladder p) (hl : WeakP L) (hm : WeakP M) (hne : ¬ RK L M)
    (x y : Orbit) :
    liftType b L x ≤ liftType b M y ↔
      ∃ j, liftType b L x ≤ prod y (b.d j) := by
  constructor
  · intro h
    rcases (seq_compare b hl (Or.inr hne) (fun _ => x) (fun _ => y)).mp h with
      ⟨e,_⟩ | hrow
    · subst M
      exact False.elim (hne (RK.refl L))
    · exact M.witness hrow
  · rintro ⟨j,h⟩
    exact h.trans (lift_bound b hm y j)

theorem cross_strict (b : Ladder p) (hl : WeakP L) (hm : WeakP M)
    (hne : ¬ RK L M) {x y : Orbit} (h : liftType b L x ≤ liftType b M y) : x < y := by
  obtain ⟨j,hj⟩ := (cross_iff b hl hm hne x y).mp h
  have hs : prod (prod x (cls b.mark)) (b.d j) ≤ prod y (b.d j) := by
    rw [prod_assoc]
    exact (prod_mono le_rfl (b.grow j)).trans ((lift_bound b hl x (j+1)).trans hj)
  exact lt_of_lt_of_le (prod_lt_of_free x b.free) (cancel_right hs)

end
end RoyalCourtHistory
