import CollatzMonks.Spine.Progression

namespace CollatzMonks.R4
open Finset

def Bad (i : ℕ) : Prop := (2*i+1)%3 ≠ 0 ∧ ¬ Hit (2*i+1)

lemma bad_ap {i : ℕ} (h : Bad i) : ¬ Hit (P i) := by
  intro hi
  apply h.2
  apply back
  rw [show C (2*i+1) = 2*P i by unfold C P; split <;> omega]
  apply back
  rw [even_step]
  exact hi

lemma seed (h : ¬ Collatz) : ∃ i, Bad i := by
  have aux : ∀ n : ℕ, 0 < n → n%3 ≠ 0 → ¬ Hit n → ∃ i, Bad i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn ht hf
      by_cases he : n%2 = 0
      · apply ih (n/2) (by omega) (by omega) (by omega)
        intro hh
        apply hf
        apply back
        simpa [C, he] using hh
      · refine ⟨n/2, ?_⟩
        unfold Bad
        rw [show 2*(n/2)+1 = n by omega]
        exact ⟨ht,hf⟩
  have hh : ¬ SolvedAP := fun hp => h (progression_iff.mp hp)
  unfold SolvedAP at hh
  push_neg at hh
  obtain ⟨j,hj⟩ := hh
  exact aux (P j) (by unfold P; omega) (by unfold P; omega) hj

def Edge (i j : ℕ) : Prop :=
  P j = 2*i+1 ∨ P j = 2*(2*i+1) ∨ P j = 4*(2*i+1) ∨
  P j = 8*(2*i+1) ∨ P j = 16*(2*i+1) ∨ P j = 32*(2*i+1)

lemma parent_unique {i k j : ℕ} (h : Edge i j) (g : Edge k j) : i = k := by
  unfold Edge at *
  omega

lemma child_bad {i j : ℕ} (hi : Bad i) (e : Edge i j)
    (hj : (2*j+1)%3 ≠ 0) : Bad j := by
  refine ⟨hj, ?_⟩
  intro hh
  have hp : Hit (P j) := by
    obtain ⟨t, ht⟩ := hh
    cases t with
    | zero =>
      change 2*j+1 = 1 at ht
      have hj0 : j = 0 := by omega
      subst j
      exact ⟨1, by rfl⟩
    | succ t =>
      rw [Function.iterate_succ_apply,
          show C (2*j+1) = 2*P j by unfold C P; split <;> omega] at ht
      exact strip ⟨t,ht⟩
  apply hi.2
  rcases e with e|e|e|e|e|e
  all_goals rw [e] at hp
  · exact hp
  · exact strip hp
  · rw [show 4*(2*i+1) = 2*(2*(2*i+1)) by ring] at hp
    exact strip (strip hp)
  · rw [show 8*(2*i+1) = 2*(2*(2*(2*i+1))) by ring] at hp
    exact strip (strip (strip hp))
  · rw [show 16*(2*i+1) = 2*(2*(2*(2*(2*i+1)))) by ring] at hp
    exact strip (strip (strip (strip hp)))
  · rw [show 32*(2*i+1) = 2*(2*(2*(2*(2*(2*i+1))))) by ring] at hp
    exact strip (strip (strip (strip (strip hp))))

def Pair (i a b : ℕ) : Prop :=
  a < b ∧ b < 22*(i+1) ∧ Edge i a ∧ Edge i b ∧
  (2*a+1)%3 ≠ 0 ∧ (2*b+1)%3 ≠ 0

set_option maxHeartbeats 2000000 in
lemma split_pair (i : ℕ) (h : Bad i) : ∃ a b, Pair i a b := by
  have hm := h.1
  have cases9 : i%9 = 0 ∨ i%9 = 2 ∨ i%9 = 3 ∨ i%9 = 5 ∨ i%9 = 6 ∨ i%9 = 8 := by omega
  rcases cases9 with hc|hc|hc|hc|hc|hc
  · refine ⟨12*(i/9)+0, 48*(i/9)+2, ?_⟩
    unfold Pair Edge P
    refine ⟨by omega, by omega, ?_, ?_, by omega, by omega⟩
    · right; left; omega
    · right; right; right; left; omega
  · refine ⟨24*(i/9)+6, 96*(i/9)+26, ?_⟩
    unfold Pair Edge P
    refine ⟨by omega, by omega, ?_, ?_, by omega, by omega⟩
    · right; right; left; omega
    · right; right; right; right; left; omega
  · refine ⟨48*(i/9)+18, 192*(i/9)+74, ?_⟩
    unfold Pair Edge P
    refine ⟨by omega, by omega, ?_, ?_, by omega, by omega⟩
    · right; right; right; left; omega
    · right; right; right; right; right; omega
  · refine ⟨6*(i/9)+3, 24*(i/9)+14, ?_⟩
    unfold Pair Edge P
    refine ⟨by omega, by omega, ?_, ?_, by omega, by omega⟩
    · left; omega
    · right; right; left; omega
  · refine ⟨12*(i/9)+8, 192*(i/9)+138, ?_⟩
    unfold Pair Edge P
    refine ⟨by omega, by omega, ?_, ?_, by omega, by omega⟩
    · right; left; omega
    · right; right; right; right; right; omega
  · refine ⟨6*(i/9)+5, 96*(i/9)+90, ?_⟩
    unfold Pair Edge P
    refine ⟨by omega, by omega, ?_, ?_, by omega, by omega⟩
    · left; omega
    · right; right; right; right; left; omega

lemma generation (i : ℕ) (hi : Bad i) (r : ℕ) :
    ∃ S : Finset ℕ, S.card = 2^r ∧ ∀ j ∈ S, Bad j ∧ j < (i+1)*22^r := by
  classical
  have pairs : ∀ x, ∃ a b, Bad x → Pair x a b := by
    intro x
    by_cases h : Bad x
    · obtain ⟨a,b,hp⟩ := split_pair x h
      exact ⟨a,b,fun _ => hp⟩
    · exact ⟨0,0,fun hx => (h hx).elim⟩
  choose f g hp using pairs
  induction r with
  | zero => exact ⟨{i}, by simp, by simp [hi]⟩
  | succ r ih =>
    obtain ⟨S,hc,hs⟩ := ih
    have hh : ∀ x ∈ S, Pair x (f x) (g x) := fun x hx => hp x (hs x hx).1
    have hf : Set.InjOn f (↑S : Set ℕ) := by
      intro x hx y hy eq
      have e := (hh x hx).2.2.1
      rw [eq] at e
      exact parent_unique e (hh y hy).2.2.1
    have hg : Set.InjOn g (↑S : Set ℕ) := by
      intro x hx y hy eq
      have e := (hh x hx).2.2.2.1
      rw [eq] at e
      exact parent_unique e (hh y hy).2.2.2.1
    have hd : Disjoint (S.image f) (S.image g) := by
      apply Finset.disjoint_left.mpr
      intro z hz hw
      obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp hz
      obtain ⟨y,hy,ey⟩ := Finset.mem_image.mp hw
      have e := (hh x hx).2.2.1
      rw [ex, ← ey] at e
      have xy := parent_unique e (hh y hy).2.2.2.1
      subst y
      exact (hh x hx).1.ne (ex.trans ey.symm)
    refine ⟨S.image f ∪ S.image g, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn hf,
        Finset.card_image_of_injOn hg, hc, pow_succ]
      omega
    · intro z hz
      rw [pow_succ, ← Nat.mul_assoc]
      rcases Finset.mem_union.mp hz with h|h
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨ha,hb,e,_,hm,_⟩ := hh x hx
        obtain ⟨hu,hv⟩ := hs x hx
        exact ⟨child_bad hu e hm, by omega⟩
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
        obtain ⟨_,hb,_,e,_,hm⟩ := hh x hx
        obtain ⟨hu,hv⟩ := hs x hx
        exact ⟨child_bad hu e hm, by omega⟩

lemma count_failed (T N : ℕ) (S : Finset ℕ) (h : ∀ i ∈ S, ¬ Hit (P i) ∧ i < N) :
    S.card ≤ B T N := by
  induction N generalizing S with
  | zero =>
    have he : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      (fun i hi => Nat.not_lt_zero i (h i hi).2)
    simp [he]
  | succ n ih =>
    by_cases hn : n ∈ S
    · have ht := ih (S.erase n) (by
        intro i hi
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hi
        obtain ⟨ha,hb⟩ := h i hm
        exact ⟨ha,by omega⟩)
      rw [Finset.card_erase_of_mem hn] at ht
      rw [B_step T n (h n hn).1]
      omega
    · apply le_trans _ (B_mono T (Nat.le_succ n))
      apply ih S
      intro i hi
      have hne : i ≠ n := fun e => hn (e ▸ hi)
      obtain ⟨ha,hb⟩ := h i hi
      exact ⟨ha, by omega⟩

end CollatzMonks.R4
