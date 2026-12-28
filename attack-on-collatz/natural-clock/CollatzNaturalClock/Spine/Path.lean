import CollatzNaturalClock.Spine.Transfer

namespace CollatzNaturalClock

set_option autoImplicit false
set_option maxHeartbeats 800000

structure Track (n t v : ℕ) : Prop where
  last : ord n t = v
  before : ∀ j : ℕ, j < t → ord n j ≠ 1
  bound : ∀ j : ℕ, 0 < j → j ≤ t → 4^j * ord n j ^ 3 < 3^j * n^3

theorem Track.start (n : ℕ) : Track n 0 n :=
  ⟨rfl, fun _ h => False.elim (by omega), fun _ h l => False.elim (by omega)⟩

theorem Track.extend {n t v w : ℕ} (a : Track n t v) (hv : v ≠ 1)
    (hs : step v = w) (hb : 4^(t+1)*w^3 < 3^(t+1)*n^3) :
    Track n (t+1) w := by
  have he : ord n (t+1) = w := by rw [ord, a.last, hs]
  refine ⟨he, ?_, ?_⟩
  · intro j hj
    by_cases h : j = t
    · rw [h, a.last]
      exact hv
    · exact a.before j (by omega)
  · intro j hj ht
    by_cases h : j = t+1
    · rw [h, he]
      exact hb
    · exact a.bound j hj (by omega)

theorem Track.halve {n t w : ℕ} (a : Track n t (2*w)) (hw : 0 < w) :
    Track n (t+1) w := by
  have h : 4^t*(2*w)^3 ≤ 3^t*n^3 := by
    by_cases ht : t = 0
    · subst t
      have he : n = 2*w := a.last
      simp [he]
    · have h' := a.bound t (by omega) le_rfl
      rw [a.last] at h'
      exact h'.le
  apply a.extend (by omega) (step_double w)
  rw [pow_succ (4 : ℕ) t, pow_succ (3 : ℕ) t]
  have hp : 0 < 4^t*w^3 := by positivity
  linarith only [h, hp]

theorem Track.descend {n t w a : ℕ} (h : Track n t (2^a*w)) (hw : 0 < w) :
    Track n (t+a) w := by
  induction a generalizing t with
  | zero => simpa using h
  | succ a ih =>
    rw [pow_succ', mul_assoc] at h
    rw [show t + (a+1) = t+1+a by omega]
    exact ih (h.halve (by positivity))

/-- The extra ordinary iterate for an odd departure cannot be omitted. -/
theorem Track.short {n t v : ℕ} (h : Track n t v) (hv : 1 < v)
    (hw : 1 < shortcut v)
    (hm : Margin n (t+1+v%2) (shortcut v)) :
    Track n (t+1+v%2) (shortcut v) := by
  by_cases he : v%2 = 0
  · have hd : v = 2 * shortcut v := by rw [shortcut, if_pos he]; omega
    rw [he, add_zero]
    have h' : Track n t (2 * shortcut v) := by
      rw [hd] at h
      exact h
    exact h'.halve (by omega)
  · have ho : v%2 = 1 := by omega
    have hs : step v = 2*shortcut v := by
      rw [step, shortcut, if_neg he, if_neg he]
      omega
    rw [ho] at hm ⊢
    have hsp : 4^(t+1)*(2*shortcut v)^3 < 3^(t+1)*n^3 := by
      unfold Margin at hm
      rw [pow_succ (4:ℕ) (t+1), pow_succ (3:ℕ) (t+1)] at hm
      linarith only [hm]
    exact (h.extend (by omega) hs hsp).halve (by omega)

def arrival (e m d : ℕ) : ℕ := 6 + (2*m + (m-d)) + e

theorem Row.track {e m d x : ℕ} (a : Row e m d x) (i : ℕ) (hi : i ≤ 2*m) :
    Track (64*x) (6+(i+oddCount x i)) (site x i) := by
  induction i with
  | zero =>
    have hx : 1 < x := a.high 0 (by omega)
    exact (Track.start (2^6*x)).descend (a := 6) (w := x) (by omega)
  | succ i ih =>
    have hn : 1 < shortcut (site x i) := a.high (i+1) hi
    have hm := a.margin (i+1) hi
    have he : 6 + (i+1 + oddCount x (i+1)) =
        6 + (i+oddCount x i) + 1 + site x i % 2 := by rw [oddCount]; omega
    rw [he] at hm ⊢
    exact (ih (by omega)).short (a.high i (by omega)) hn hm

theorem Row.pass {e m d x : ℕ} (a : Row e m d x) :
    Pass (64*x) (arrival e m d) := by
  have h := a.track (2*m) le_rfl
  rw [a.terminal, a.odds] at h
  have h' : Track (64*x) (6+(2*m+(m-d))) (2^e*1) := by simpa using h
  have hf := h'.descend (a := e) (w := 1) (by decide)
  exact ⟨⟨hf.last, hf.before⟩, hf.bound⟩

theorem first_unique {n s t : ℕ} (hs : First n s) (ht : First n t) : s=t := by
  rcases lt_trichotomy s t with h | h | h
  · exact False.elim (ht.2 _ h hs.1)
  · exact h
  · exact False.elim (hs.2 _ h ht.1)

end CollatzNaturalClock
