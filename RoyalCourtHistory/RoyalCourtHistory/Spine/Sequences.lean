import RoyalCourtHistory.Spine.Copies

/-! The boundary of the sequence comparison theorem. -/
set_option autoImplicit false
namespace RoyalCourtHistory
noncomputable section

variable {p : Set Orbit} {L M : Point}

/-- A strictly increasing chain of constants has no minimal upper bound
among the lifts of nondecreasing sequences. The index takes one step
less than the current bound, avoiding division in (189). -/
theorem smaller_upper (b : Ladder p) (hl : WeakP L) {a y : ℕ → Orbit}
    (ha : StrictMono a) (hy : Monotone y)
    (hu : ∀ j, liftType b L (a j) ≤ seqLift b L y) :
    ∃ w : ℕ → Orbit, Monotone w ∧ seqLift b L w < seqLift b L y ∧
      ∀ j, liftType b L (a j) ≤ seqLift b L w := by
  classical
  have he (j : ℕ) : L.large (fun n => a j ≤ y n) :=
    (seq_iff b hl (x := fun _ => a j) (fun _ _ _ => le_rfl) y).mp (hu j)
  let P (n i : ℕ) := a (i+1) ≤ y n
  let k (n : ℕ) := Nat.findGreatest (P n) n
  have hk : Monotone k := by
    intro i j h
    exact Nat.findGreatest_mono (P := P i) (Q := P j) (fun _ a' => le_trans a' (hy h)) h
  let w (i : ℕ) := a (k i)
  have hw : Monotone w := ha.monotone.comp hk
  have hs : L.large (fun n => w n < y n) := by
    refine L.mono (he 1) ?_
    intro n hn
    have hh : P n (k n) := Nat.findGreatest_spec (P := P n) (Nat.zero_le n) hn
    exact lt_of_lt_of_le (ha (Nat.lt_succ_self (k n))) hh
  refine ⟨w,hw,lt_of_le_not_ge ((seq_iff b hl hw y).mpr
    (L.mono hs (fun _ h => h.le))) ?_,?_⟩
  · intro h
    obtain ⟨_,u,v⟩ := L.witness (L.both hs ((seq_iff b hl hy w).mp h))
    exact (not_le_of_gt u) v
  · intro j
    apply (seq_iff b hl (x := fun _ => a j) (fun _ _ _ => le_rfl) w).mpr
    refine L.mono (L.both (hl.free j) (he (j+1))) ?_
    intro n hn
    exact ha.monotone (Nat.le_findGreatest (P := P n) (le_of_lt hn.1) hn.2)

private theorem weak_image {A : ℕ → Point} (hm : WeakP M) (h : RK M (rows L A)) :
    RK M L ∨ L.large (fun n => RK M (A n)) := by
  obtain ⟨f,hf⟩ := h
  let D (i : ℕ) := image (A i) (fun k => f (pack i k))
  by_cases a : L.large (fun i => ∃ j, (D i).large (fun k => k = j))
  · obtain ⟨s,hs⟩ := L.choose_ae (r := fun i j => (D i).large (fun k => k = j)) a
    refine Or.inl ⟨s,?_⟩
    intro q
    refine (hf q).trans ?_
    change L.large (fun i => (D i).large q) ↔ _
    exact L.congr (L.mono hs (fun i hi => (D i).at_value hi q))
  · obtain ⟨q,hq,hsep⟩ := hm.sep D
    have hq' : L.large (fun i => (D i).large q) := (hf q).mp hq
    refine Or.inr (L.mono (L.both ((L.neg _).mpr a) hq') ?_)
    intro i hi
    have e : D i = M := by
      by_contra hn
      exact hsep i ((free_or_fixed (D i)).resolve_right hi.1) hn hi.2
    rw [← e]
    exact ⟨_,push_image (A i) (fun k => f (pack i k))⟩

private theorem weak_prod (hm : WeakP M) {x y : Orbit} (h : cls M ≤ prod x y) :
    cls M ≤ x ∨ cls M ≤ y := by
  obtain ⟨X,rfl⟩ := has_rep x
  obtain ⟨Y,rfl⟩ := has_rep y
  rw [prod_cls] at h
  rcases weak_image (L := X) (A := fun _ => Y) hm (cls_le.mp h) with e | e
  · exact Or.inl (cls_le.mpr e)
  · exact Or.inr (cls_le.mpr ((X.const_iff (RK M Y)).mp e))

/-- The extra premise is the countable special case of the BX40 choice
of weak P points above the specified bounds. Avoidance suffices. -/
theorem unrestricted_failure (b : Ladder p) (hl : WeakP L)
    (X : ℕ → Point) (hw : ∀ n, WeakP (X n))
    (hi : ∀ i j, i ≠ j → ¬ RK (X i) (X j))
    (ho : ∀ i, ¬ RK (X i) L) (hb : ∀ i j, ¬ cls (X i) ≤ b.d j) :
    ∃ x y : ℕ → Orbit, seqLift b L x < seqLift b L y ∧ ∀ n, ¬ x n ≤ y n := by
  let x (i : ℕ) := cls (X i)
  let a (i : ℕ) := prod (x i) (b.d i)
  let z := seqLift b L x
  refine ⟨x,fun _ => z,lift_strict b hl z,?_⟩
  intro i h
  have hh : RK (X i) (rows L (fun n => rep (a n))) := h
  have hrows := (weak_image (hw i) hh).resolve_left (ho i)
  obtain ⟨j,hj,hij⟩ := L.witness (L.both hrows (hl.free i))
  have hle : cls (X i) ≤ cls (rep (a j)) := cls_le.mpr hj
  rw [cls_rep] at hle
  have hk := (weak_prod (x := x j) (y := b.d j) (hw i) hle).resolve_right (hb i j)
  exact hi i j (Nat.ne_of_lt hij) hk

end
end RoyalCourtHistory
