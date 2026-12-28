import CollatzFastShell.Spine.Defs

/-! Ordinary paths. The index k is the credit shifted by two, so even
    the intermediate vertex of OE carries a natural number. -/
namespace CollatzFastShell

noncomputable section
set_option autoImplicit false

theorem walk_head (x i : ℕ) : walk x (i+1) = walk (C x) i :=
  Function.iterate_succ_apply C i x

theorem walk_more (x i j : ℕ) : walk x (i+j) = walk (walk x i) j := by
  unfold walk
  rw [Nat.add_comm i j, Function.iterate_add_apply]

theorem even_back (x : ℕ) : C (2*x) = x := by
  unfold C
  split <;> omega

theorem odd_back {x y : ℕ} (e : 3*y+1 = 2*x) : C y = 2*x := by
  unfold C
  split <;> omega

theorem hit_unique {x t u : ℕ} (h : Hit x t) (g : Hit x u) : t = u := by
  rcases lt_trichotomy t u with hl|he|hg
  · exact (g.2 t hl h.1).elim
  · exact he
  · exact (h.2 u hg g.1).elim

theorem remaining_hit {x t i : ℕ} (h : Hit x t) (hi : i ≤ t) :
    Hit (walk x i) (t-i) := by
  constructor
  · rw [← walk_more, Nat.add_sub_of_le hi]
    exact h.1
  · intro j hj
    rw [← walk_more]
    exact h.2 (i+j) (by omega)

/-- A bounded simple first-hit path cannot spend more than N steps below N. -/
theorem hit_length {N x t : ℕ} (h : Hit x t)
    (bound : ∀ i, i ≤ t → walk x i < N) : t < N := by
  have inj : Set.InjOn (walk x) (↑(Finset.range (t+1)) : Set ℕ) := by
    intro i hi j hj he
    have li : i < t+1 := Finset.mem_range.mp hi
    have lj : j < t+1 := Finset.mem_range.mp hj
    have a := remaining_hit (i := i) h (by omega)
    rw [he] at a
    have e := hit_unique a (remaining_hit (i := j) h (by omega))
    omega
  have maps : Set.MapsTo (walk x) (↑(Finset.range (t+1)) : Set ℕ)
      (↑(Finset.range N) : Set ℕ) := by
    intro i hi
    exact Finset.mem_range.mpr (bound i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have hh : (Finset.range (t+1)).card ≤ (Finset.range N).card :=
    Finset.card_le_card_of_injOn (walk x) maps inj
  simp only [Finset.card_range] at hh
  omega

/-- At intermediate skipped vertices k may reach 36. Prefix accounting
    is imposed only at positive times just after an ordinary halving. -/
structure Track (N x t k : ℕ) : Prop where
  hit : Hit x t
  bound : ∀ i : ℕ, i ≤ t → walk x i < N
  total : 7 * odds x t + k ≤ 2*t+12
  pref : ∀ i : ℕ, 0 < i → i ≤ t → walk x (i-1) % 2 = 0 →
    7 * odds x i + k ≤ 2*i+34
  odd : ∀ i : ℕ, i < t → walk x i % 2 = 1 →
    5 ≤ walk x i ∧ walk x i % 3 ≠ 0 ∧ 7 * odds (walk x i) (t-i) ≤ 2*(t-i)+12

theorem Track.prepend {N x t k y u : ℕ} (a : Track N x t k)
    (e : C y = x) (hy : 2 ≤ y) (bn : y < N)
    (pay : u + 7*(y%2) ≤ k+2)
    (cap : y%2 = 0 → k ≤ 34)
    (unit : y%2 = 1 → 5 ≤ y ∧ y%3 ≠ 0) : Track N y (t+1) u := by
  have step : ∀ i, walk y (i+1) = walk x i := fun i => by rw [walk_head, e]
  have budget : 7 * odds y (t+1) + u ≤ 2*(t+1)+12 := by
    rw [odds, e]
    have ht := a.total
    omega
  refine ⟨⟨?_, ?_⟩, ?_, budget, ?_, ?_⟩
  · rw [step]
    exact a.hit.1
  · intro j hi
    cases j with
    | zero =>
      change y ≠ 1
      omega
    | succ i =>
      rw [step]
      exact a.hit.2 i (by omega)
  · intro j hi
    cases j with
    | zero => exact bn
    | succ i =>
      rw [step]
      exact a.bound i (by omega)
  · intro j hi hle hp
    cases j with
    | zero => omega
    | succ i =>
      rw [odds, e]
      cases i with
      | zero =>
        change y%2 = 0 at hp
        have hk := cap hp
        rw [odds, hp, zero_add]
        omega
      | succ i =>
        change walk y (i+1) % 2 = 0 at hp
        rw [step] at hp
        have h := a.pref (i+1) (by omega) (by omega) hp
        omega
  · intro j hi hp
    cases j with
    | zero =>
      change y%2 = 1 at hp
      refine ⟨(unit hp).1, (unit hp).2, ?_⟩
      change 7 * odds y (t+1) ≤ 2*(t+1)+12
      omega
    | succ i =>
      rw [step] at hp ⊢
      rw [show t+1-(i+1) = t-i by omega]
      exact a.odd i (by omega) hp

theorem Track.E {N x t k u : ℕ} (a : Track N x t k)
    (hx : 0 < x) (bn : 2*x < N) (cap : k ≤ 34) (pay : u ≤ k+2) :
    Track N (2*x) (t+1) u :=
  a.prepend (y := 2*x) (u := u) (even_back x) (by omega) bn (by omega)
    (fun _ => cap) (by intro h; omega)

theorem Track.O {N x t k y u : ℕ} (a : Track N x t k)
    (bn : 2*x < N) (cap : k ≤ 34) (e : 3*y+1 = 2*x)
    (hy : 5 ≤ y) (unit : y%3 ≠ 0) (pay : u+3 ≤ k) :
    Track N y (t+2) u :=
  (a.E (u := k+2) (by omega) bn cap le_rfl).prepend
    (y := y) (u := u) (odd_back e) (by omega) (by omega) (by omega)
    (by intro h; omega) (fun _ => ⟨hy, unit⟩)

theorem root_track {N : ℕ} (hN : 16 < N) : Track N 8 3 18 := by
  have a : Track N 1 0 12 := by
    refine ⟨⟨rfl, by intro i hi; omega⟩, ?_, by decide, ?_, ?_⟩
    · intro i hi
      have : i = 0 := by omega
      subst i
      change 1 < N
      omega
    · intro i hi hu
      omega
    · intro i hi
      omega
  have b : Track N 2 1 14 := a.E (u := 14) (by decide) (by omega) (by decide) (by decide)
  have c : Track N 4 2 16 := b.E (u := 16) (by decide) (by omega) (by decide) (by decide)
  exact c.E (u := 18) (by decide) (by omega) (by decide) (by decide)

/-- A descendant recognises its ancestor at a fixed distance from first hit. -/
def Below (n x t : ℕ) : Prop :=
  ∃ T : ℕ, Hit n T ∧ t ≤ T ∧ walk n (T-t) = x

theorem Below.up {n y t : ℕ} (h : Below n y (t+1)) :
    Below n (C y) t := by
  obtain ⟨T, a, b, e⟩ := h
  refine ⟨T, a, by omega, ?_⟩
  rw [show T-t = (T-(t+1))+1 by omega, walk_more, e] <;> rfl

theorem Below.unique {n x y t : ℕ} (a : Below n x t)
    (b : Below n y t) : x = y := by
  obtain ⟨T, f, _, e⟩ := a
  obtain ⟨U, g, _, d⟩ := b
  have eq := hit_unique f g
  subst U
  exact e.symm.trans d

theorem Below.self {n t : ℕ} (h : Hit n t) : Below n n t :=
  ⟨t, h, le_rfl, by rw [Nat.sub_self] <;> rfl⟩

end
end CollatzFastShell
