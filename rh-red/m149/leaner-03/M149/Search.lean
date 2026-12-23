import M149.Product
namespace M149
set_option autoImplicit false

def Admissible (q n : ℕ) := 2 ≤ q ∧ (q+n)%2 = 0
def Comparisons := ∀ q n : ℕ, Admissible q n → A q n ≤ B q n

theorem firstPair : blank ⟶* pair 0 1 := k0.trans (k1 0 0)

theorem reachable_ok (hn : Nonhalting) {n b : ℕ} (hb : 1 ≤ b)
    (h : blank ⟶* pair n b) : A (b+1) n ≤ B (b+1) n := by
  by_contra! hbad
  exact hn (h.back (failPair n b hb hbad))

theorem diagonal (hn : Nonhalting) (d : ℕ) :
    ∀ n b : ℕ, 1 ≤ b → n+b=2*d+1 → blank ⟶* pair n b := by
  induction d with
  | zero =>
    intro n b hb he
    rw [show n=0 by omega, show b=1 by omega]
    exact firstPair
  | succ d prev =>
    have e := prev 0 (2*d+1) (by omega) (by omega)
    have beginRow := e.trans ((passPair _ _ (by omega) (reachable_ok hn (by omega) e)).trans
      (k2 (2*d+1)))
    intro n b hb he
    induction b generalizing n with
    | zero => omega
    | succ b ih =>
      by_cases h : b = 0
      · rw [h, show n=2*d+1+1 by omega]
        exact beginRow
      · have r := ih (n+1) (by omega) (by omega)
        exact r.trans ((passPair _ _ (by omega) (reachable_ok hn (by omega) r)).trans (k1 n b))

theorem comparisons_of_nonhalting (hn : Nonhalting) : Comparisons := by
  rintro q n ⟨hq,he⟩
  obtain ⟨b,rfl⟩ : ∃ b, q=b+1 := ⟨q-1,by omega⟩
  apply reachable_ok hn (by omega)
  exact diagonal hn ((b+n)/2) n b (by omega) (by omega)

theorem halted_fixed {x : C} (h : x.q = 149) (n : ℕ) : run n x = x := by
  have hs : step x = x := by simp [step, h]
  induction n with
  | zero => rfl
  | succ n ih => rw [run,hs,ih]

theorem fewer {x y : C} {k : ℕ} (h : x ⟶* y) (ne : x.q ≠ y.q)
    (hy : y.q ≠ 149) (hk : (run k x).q = 149) :
    ∃ j < k, (run j y).q = 149 := by
  obtain ⟨t,ht⟩ := h
  have pos : 0 < t := by
    cases t with
    | zero => exact (ne (congrArg C.q ht)).elim
    | succ t => omega
  have lt : t < k := by
    by_contra! ge
    have e : run t x = run k x := by
      conv => lhs; rw [show t = k+(t-k) by omega, run_add, halted_fixed hk]
    exact hy (by rw [← ht,e,hk])
  refine ⟨k-t,by omega,?_⟩
  rw [← ht, ← run_add, show t+(k-t)=k by omega,hk]

theorem infinite_pairs (h : Comparisons) (k n b : ℕ) (ha : Admissible (b+1) n)
    (hk : (run k (pair n b)).q = 149) : False := by
  have good := h _ _ ha
  unfold Admissible at ha
  obtain ⟨j,hj,hj'⟩ := fewer (passPair n b (by omega) good)
    (show (0:ℕ) ≠ 22 by decide) (show (22:ℕ) ≠ 149 by decide) hk
  cases n with
  | zero =>
    obtain ⟨i,hi,hi'⟩ := fewer (k2 b) (show (22:ℕ) ≠ 0 by decide)
      (show (0:ℕ) ≠ 149 by decide) hj'
    exact infinite_pairs h i (b+1) 1 (by unfold Admissible; omega) hi'
  | succ n =>
    obtain ⟨i,hi,hi'⟩ := fewer (k1 n b) (show (22:ℕ) ≠ 0 by decide)
      (show (0:ℕ) ≠ 149 by decide) hj'
    exact infinite_pairs h i n (b+1) (by unfold Admissible; omega) hi'
termination_by k
decreasing_by all_goals omega

theorem nonhalting_of_comparisons (h : Comparisons) : Nonhalting := by
  rintro ⟨k,hk⟩
  obtain ⟨j,_,hj⟩ := fewer k0 (show (0:ℕ) ≠ 22 by decide)
    (show (22:ℕ) ≠ 149 by decide) hk
  obtain ⟨i,_,hi⟩ := fewer (k1 0 0) (show (22:ℕ) ≠ 0 by decide)
    (show (0:ℕ) ≠ 149 by decide) hj
  exact infinite_pairs h i 0 1 (by unfold Admissible; decide) hi

theorem blank_iff_comparisons : Nonhalting ↔ Comparisons :=
  ⟨comparisons_of_nonhalting,nonhalting_of_comparisons⟩

theorem halt_iff : Halts blank ↔ ∃ q n, Admissible q n ∧ B q n < A q n := by
  have h := not_congr blank_iff_comparisons
  simpa [Nonhalting,Comparisons,not_forall] using h

#print axioms blank_iff_comparisons
#print axioms halt_iff
end M149
