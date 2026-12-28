import CollatzFastShell.Spine.Cut

/-! Hit times are strictly less than N, so induction on unused
    ordinary time suffices for the inverse tree. -/
namespace CollatzFastShell
noncomputable section
set_option autoImplicit false

def Layer (m : LocalMass) (N f : ℕ) : Prop :=
  ∀ x t d b j : ℕ, N ≤ t+f → 5 ≤ x → x%3 = 2 → d ≤ 32 →
    Room N x b → 12 ≤ d+2*b → Track N x t (d+2) →
    Batch N (fun n => Below n x t) (m.w N j d x) (emit N f x d) (visits N f x d) (slack x d)

section
variable {m : LocalMass} {N f x t d b : ℕ}

private theorem branch_EE (ih : Layer m N f) (j : ℕ)
    (time : N ≤ t+(f+1)) (hx : 5 ≤ x) (rx : x%3 = 2)
    (hd : d ≤ 32) (u : Room N (2*x) b) (go : 15 ≤ d+2*(b+1))
    (a : Track N x t (d+2)) :
    Batch N (EvenSide x t) (m.w N j (min 32 (d+4)) (4*x)) (emitEE (emit N f) N x d)
      (visitsEE (visits N f) N x d) (slack (4*x) (min 32 (d+4))) := by
  have e := a.E (u := min 34 (d+4)) (by omega) u.lt (by omega) (by omega)
  cases b with
  | zero =>
    have h : N ≤ 2*(2*x) := by simpa using u.full
    have low : N ≤ 2*(2^0*(4*x)) := by simp only [pow_zero, one_mul] <;> omega
    simp only [emitEE, visitsEE, if_pos (show N ≤ 4*x by omega)]
    exact Batch.one (P := EvenSide x t) (k := slack (4*x) (min 32 (d+4)))
      (m.stop N j (min 32 (d+4)) (4*x) 0
        (by omega) (by omega) low (Or.inl rfl)) h u.lt
      (e.safe (by omega) (by omega)) (Or.inl rfl) (slack_ub _ _)
  | succ b =>
    have r := room_step.mp u
    have g := e.E (u := min 32 (d+4) + 2) (by omega) r.lt (by omega) (by omega)
    rw [show 2*(2*x) = 4*x by omega] at g r
    have re : (4*x)%3 = 2 := by
      rw [Nat.mul_mod, rx] <;> decide
    have s := ih (4*x) (t+2) (min 32 (d+4)) b j
      (by omega) (by omega) re (by omega) r (by omega) g
    have h4 := r.lt
    simp only [emitEE, visitsEE, if_neg (not_le_of_gt h4)]
    exact s.map (Q := EvenSide x t) le_rfl (fun _ q => Or.inr q)

private theorem branch_O (ih : Layer m N f) (j : ℕ)
    (time : N ≤ t+(f+1)) (hx : 5 ≤ x)
    (hd : d ≤ 32) (u : Room N (2*x) b) (go : 15 ≤ d+2*(b+1))
    (a : Track N x t (d+2)) (h : x%9 = 8 ∧ 3 ≤ d) :
    Batch N (OddSide x t) (m.w N j (d-3) ((2*x-1)/3))
      (emit N f ((2*x-1)/3) (d-3)) (visits N f ((2*x-1)/3) (d-3)) (slack ((2*x-1)/3) (d-3)) := by
  obtain ⟨classX,credit⟩ := h
  have repr := Nat.mod_add_div x 9
  rw [classX] at repr
  let y := (2*x-1)/3
  have form : y = 5 + 3*(2*(x/9)) := by
    dsimp [y]
    omega
  have ey : 3*y+1 = 2*x := by omega
  have hy : 5 ≤ y := by omega
  have ry : y%3 = 2 := by
    rw [form, Nat.add_mul_mod_self_left] <;> decide
  have v := u.lt
  obtain ⟨c,r⟩ := room_exists (x := y) (N := N) (by omega) (by omega)
  have hc := (room_step.mpr u).anti r (by omega)
  have g := a.O (u := (d-3)+2) v (by omega) ey hy (by omega) (by omega)
  have s := ih y (t+2) (d-3) c j (by omega) hy ry (by omega) r (by omega) g
  exact s.map (Q := OddSide x t) le_rfl (fun _ q => ⟨y,ey,q⟩)

private theorem branch_OE (ih : Layer m N f) (j : ℕ)
    (time : N ≤ t+(f+1)) (hx : 5 ≤ x)
    (hd : d ≤ 32) (u : Room N (2*x) b) (go : 15 ≤ d+2*(b+1))
    (a : Track N x t (d+2)) (h : x%9 = 2 ∧ 1 ≤ d) :
    Batch N (OddSide x t) (m.w N j (d-1) ((4*x-2)/3))
      (emit N f ((4*x-2)/3) (d-1)) (visits N f ((4*x-2)/3) (d-1)) (slack ((4*x-2)/3) (d-1)) := by
  obtain ⟨classX,credit⟩ := h
  have repr := Nat.mod_add_div x 9
  rw [classX] at repr
  let y := (2*x-1)/3
  have form : y = 1 + 3*(2*(x/9)) := by
    dsimp [y]
    omega
  have ey : 3*y+1 = 2*x := by omega
  have hy : 5 ≤ y := by omega
  have ry : y%3 = 1 := by
    rw [form, Nat.add_mul_mod_self_left] <;> decide
  have v := u.lt
  obtain ⟨c,r⟩ := room_exists (x := 2*y) (N := N) (by omega) (by omega)
  have hc := u.anti r (by omega)
  have g := a.O (u := d-1) v (by omega) ey hy (by omega) (by omega)
  have ge := g.E (u := (d-1)+2) (by omega) r.lt (by omega) (by omega)
  have re : (2*y)%3 = 2 := by
    rw [Nat.mul_mod, ry] <;> decide
  have s := ih (2*y) (t+3) (d-1) c j (by omega) (by omega)
    re (by omega) r (by omega) ge
  rw [show (4*x-2)/3 = 2*y by omega]
  exact s.map (Q := OddSide x t) le_rfl (fun _ q => ⟨y,ey,by simpa only [even_back] using q.up⟩)

end

/-- Uniform in the mass index j. At zero its predecessor is still zero. -/
theorem bx42 (m : LocalMass) (N f : ℕ) : Layer m N f := by
  induction f with
  | zero =>
    intro x t d b j time _ _ _ _ _ a
    have := hit_length a.hit a.bound
    omega
  | succ f ih =>
    intro x t d b j time hx rx hd r bank a
    simp only [emit, visits, spare_eq r 8]
    by_cases stop : b = 0 ∨ d+2*b ≤ 14
    · simp only [min_eq_left (show b ≤ 8 by omega), if_pos stop]
      obtain ⟨ok,anc⟩ := pad a (by omega) r (by omega) (by omega)
      exact Batch.one (P := fun n => Below n x t) (k := slack x d)
        (m.stop N j d x b (by omega) hd r.full stop) r.full r.fits ok anc (slack_ub _ _)
    have cont : ¬ (min b 8 = 0 ∨ d+2*min b 8 ≤ 14) := by omega
    simp only [if_neg cont]
    cases b with
    | zero => exact (stop (Or.inl rfl)).elim
    | succ b =>
      have u := room_step.mp r
      have go : 15 ≤ d+2*(b+1) := by omega
      have ee := branch_EE ih (j-1) time hx rx hd u go a
      have bound := m.step N j d x rx hd
      have up : ∀ n, EvenSide x t n → Below n x t :=
        fun _ p => even_parent a (by omega) u.lt (by omega) p
      by_cases he : x%9 = 2 ∧ 1 ≤ d
      · have ho : ¬ (x%9 = 8 ∧ 3 ≤ d) := by omega
        rw [if_pos he, if_neg ho, add_zero] at bound
        simp only [if_pos he]
        exact ee.join (R := fun n => Below n x t) (r := slack x d)
          (branch_OE ih (j-1) time hx hd u go a he) bound
          (sides_disjoint a.hit) up (fun _ q => odd_parent q)
          (slack_lb _ _) (slack_lb _ _) (slack_ub _ _)
      rw [if_neg he, add_zero] at bound
      simp only [if_neg he]
      by_cases ho : x%9 = 8 ∧ 3 ≤ d
      · rw [if_pos ho] at bound
        simp only [if_pos ho]
        exact ee.join (R := fun n => Below n x t) (r := slack x d)
          (branch_O ih (j-1) time hx hd u go a ho) bound
          (sides_disjoint a.hit) up (fun _ q => odd_parent q)
          (slack_lb _ _) (slack_lb _ _) (slack_ub _ _)
      rw [if_neg ho, add_zero] at bound
      simp only [if_neg ho]
      exact (ee.map (Q := fun n => Below n x t) bound up).unary (slack_unary rx he ho)

theorem large_batch (m : LocalMass) {N : ℕ} (hN : 16 < N) :
    m.w N 28 16 8 ≤ ((starts N).card : ℝ) ∧
    (∀ n ∈ starts N, N ≤ 2*n ∧ n < N ∧ Safe N n) ∧
    work N + 5 ≤ 6*(starts N).card := by
  simp only [starts, work, if_neg (not_le_of_gt hN)]
  obtain ⟨b,hb⟩ := room_exists (N := N) (x := 8) (by decide) (by omega)
  obtain ⟨hs,cost,h⟩ := bx42 m N N 8 3 16 b 28 (by omega) (by decide)
    (by decide) (by decide) hb (by omega) (root_track hN)
  have rootSlack : slack 8 16 = 5 := by decide
  rw [rootSlack] at cost
  refine ⟨hs, ?_, cost⟩
  intro n hn
  obtain ⟨l,r,g,_⟩ := h n hn
  exact ⟨l,r,g⟩

theorem large_shell (m : MassData) {N : ℕ} (hN : 16 < N) :
    ShellSpec N (starts N) := by
  obtain ⟨hs,h,_⟩ := large_batch m.toLocalMass hN
  exact ⟨(m.root N hN).trans_le hs,h⟩

end
end CollatzFastShell
