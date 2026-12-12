import KTheta6N.Spine.Window
import KTheta6N.Spine.CellCheck

/-!
A row describes [l,right) with its left endpoint supplied by the preceding
row. The test checks contiguity, the cuts and mixing order, the left endpoint
and the exact weighted lower bound. The terminal equality fixes the last
endpoint and the full cost. There is no input for an asserted total.
-/
namespace KTheta6N.MiddleCell
noncomputable section

structure Row where
  data : Data
  right : ℚ
  A : ℚ
  B : ℚ
  cost : ℚ

def checkRows : ℚ → ℚ → ℚ → List Row → Bool
  | l, r, w, [] => decide (0 < l ∧ l = r ∧ w = 0)
  | l, r, w, v :: vs =>
    decide (0 < l ∧ l < v.right ∧
        v.cost ≤ v.A*(1/l-1/v.right) + v.B*((1/l^2-1/v.right^2)/2)) &&
      (validQ v.data l v.right v.A v.B && checkRows v.right r (w-v.cost) vs)

theorem checkedWindow {l r w : ℚ} {rows : List Row}
    (hc : checkRows l r w rows = true) : Window l r w := by
  induction rows generalizing l w with
  | nil =>
    simp only [checkRows, decide_eq_true_eq] at hc
    obtain ⟨hl, he, hw⟩ := hc
    rw [← he, hw]
    exact window_refl hl
  | cons v vs ih =>
    simp only [checkRows, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hl, hr, hc'⟩, hv, ht⟩ := hc
    have h := window_add (window_single hl hr (validQ_sound hv) hc') (ih ht)
    rw [show v.cost + (w - v.cost) = w by ring] at h
    exact h

theorem joinWindow {l m r a b w : ℚ}
    (ha : Window l m a) (hb : Window m r b) (he : a + b = w) :
    Window l r w := by
  rw [← he]
  exact window_add ha hb

end
end KTheta6N.MiddleCell
