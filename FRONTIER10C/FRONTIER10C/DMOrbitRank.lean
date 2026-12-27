import FRONTIER10C.DMPartial

/-! Transport of the largest active jet, using a single path at a time. -/

namespace FRONTIER10C.DTA
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open scoped Classical

abbrev TestIndex := Factor × ℕ
def tests (x : K) (u : TestIndex) : K := orbit x u.1 u.2
def testKey (u : TestIndex) : ℕ ×ₗ ℕ := toLex (u.1.val,u.2)

/-- The top coordinate is selected on one specified path. -/
structure JetTop (x : K) (w : Branch) (m : Den) (k : ℕ) : Prop where
  active : jetPartial ((m,w),k) x ≠ 0
  above : ∀ l, k < l → jetPartial ((m,w),l) x = 0
  beyond : ∀ n : Den, m.val < n.val → ∀ l, jetPartial ((n,w),l) x = 0

theorem exists_jet_top {x : K} {w : Branch} {m : Den} {k : ℕ}
    (h : jetPartial ((m,w),k) x ≠ 0) : ∃ n l, JetTop x w n l := by
  obtain ⟨S,hS⟩ := finite_partials x
  let T := S.filter (fun i => i.1.2 = w ∧ jetPartial i x ≠ 0)
  have ht (a : Den) (b : ℕ) (hab : jetPartial ((a,w),b) x ≠ 0) :
      ((a,w),b) ∈ T := Finset.mem_filter.mpr ⟨hS _ hab,rfl,hab⟩
  let key : Label → ℕ ×ₗ ℕ := fun i => toLex (i.1.1.val,i.2)
  obtain ⟨⟨⟨n,v⟩,l⟩, hu, hmax⟩ := Finset.exists_max_image T key ⟨_, ht m k h⟩
  obtain ⟨_,hv,ha⟩ := Finset.mem_filter.mp hu
  change v = w at hv
  subst v
  have bound (a : Den) (b : ℕ) (hab : jetPartial ((a,w),b) x ≠ 0) :
      a.val < n.val ∨ a.val = n.val ∧ b ≤ l :=
    Prod.Lex.toLex_le_toLex.mp (hmax _ (ht a b hab))
  refine ⟨n,l,ha,?_,?_⟩
  · intro j hj
    by_contra hn
    have := bound n j hn
    omega
  · intro a hna j
    by_contra hn
    have := bound a j hn
    omega

theorem JetTop.step {x : K} {w : Branch} {m : Den} {k : ℕ}
    (h : JetTop x w m k) : JetTop (D x) w m (k+1) := by
  refine ⟨?_,?_,?_⟩
  · rw [partial_D_succ, h.above _ (Nat.lt_succ_self _), map_zero, zero_add]
    exact h.active
  · intro l hl
    cases l with
    | zero => omega
    | succ l =>
      rw [partial_D_succ, h.above (l+1) (by omega), h.above l (by omega), map_zero, zero_add]
  · intro n hn l
    cases l with
    | zero => rw [partial_D_zero, h.beyond n hn, map_zero]
    | succ l =>
      rw [partial_D_succ, h.beyond n hn (l+1), h.beyond n hn l, map_zero, zero_add]

theorem JetTop.iter {x : K} {w : Branch} {m : Den} {k : ℕ}
    (h : JetTop x w m k) (j : ℕ) : JetTop (((D : K → K)^[j]) x) w m (k+j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.step

theorem JetTop.scaled {x : K} {w : Branch} {m : Den} {k : ℕ}
    (h : JetTop x w m k) (r : Factor) : JetTop (shift r x) w (stretch r m) k := by
  refine ⟨?_,?_,?_⟩
  · change jetPartial (move r ((m,w),k)) (shift r x) ≠ 0
    rw [partial_shift]
    exact fun e => h.active (shift_injective r (e.trans (map_zero (shift r)).symm))
  · intro l hl
    change jetPartial (move r ((m,w),l)) (shift r x) = 0
    rw [partial_shift, h.above l hl, map_zero]
  · intro n hn l
    by_contra he
    obtain ⟨⟨⟨a,v⟩,b⟩, hmv, hne⟩ := partial_shift_preimage he
    have hv : v = w := congrArg (fun i : Label => i.1.2) hmv
    have hm : r.val * a.val = n.val := congrArg (fun i : Label => i.1.1.val) hmv
    subst v
    change r.val * m.val < n.val at hn
    rw [← hm] at hn
    have hma : m.val < a.val := by
      by_contra! hle
      exact (not_le_of_gt hn) (Nat.mul_le_mul_left _ hle)
    exact hne (h.beyond a hma b)

theorem JetTop.test {x : K} {w : Branch} {m : Den} {k : ℕ}
    (h : JetTop x w m k) (u : TestIndex) :
    JetTop (tests x u) w (stretch u.1 m) (k + u.2) :=
  (h.iter u.2).scaled u.1

theorem JetTop.earlier {x : K} {w : Branch} {m : Den} {k : ℕ}
    (h : JetTop x w m k) {u v : TestIndex} (hle : testKey v ≤ testKey u)
    (hne : v ≠ u) :
    jetPartial ((stretch u.1 m,w), k+u.2) (tests x v) = 0 := by
  have hv := h.test v
  have hcmp : v.1.val < u.1.val ∨ v.1.val = u.1.val ∧ v.2 ≤ u.2 :=
    Prod.Lex.toLex_le_toLex.mp hle
  rcases hcmp with hlt | ⟨hr,hj⟩
  · have hm : 0 < m.val := lt_of_lt_of_le (by decide : 0 < 2) m.property
    exact hv.beyond (stretch u.1 m) (Nat.mul_lt_mul_of_pos_right hlt hm) (k + u.2)
  · have he : v.1 = u.1 := Subtype.ext hr
    have hj' : v.2 < u.2 := lt_of_le_of_ne hj (fun e => hne (Prod.ext he e))
    rw [← he]
    exact hv.above _ (by omega)

end
end FRONTIER10C.DTA
