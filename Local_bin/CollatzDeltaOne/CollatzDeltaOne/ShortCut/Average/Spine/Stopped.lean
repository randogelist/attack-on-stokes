import CollatzDeltaOne.ShortCut.Average.Spine.Terminal

/-!
A concrete implementation of the stopped masses using forward starts.
Each length is finite, and the supremum is over finite truncations.
The domination needed for the terminal estimate follows from inclusion.
-/
namespace CollatzDeltaOne.ShortCut.Average
open Finset CollatzAP
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- On a t-step path read the parities backwards, starting at its target.
Only the values with p ≤ t matter. -/
def reverseCount (t n p : ℕ) : ℕ :=
  Inverse.odds p (orbit (t-p) n)

def stop (t n h : ℕ) : ℕ :=
  sInf {p : ℕ | p ≤ t ∧ h ≤ reverseCount t n p}

/-- On a legal prefix this is precisely the translation Z_p. -/
def translation (t n p : ℕ) : ℝ :=
  (orbit t n : ℝ) - Inverse.factor p (orbit (t-p) n) * (orbit (t-p) n : ℝ)

def width (r : ℕ) : ℝ := Real.sqrt ((r:ℝ) * Real.log (r:ℝ))

def tests (r h : ℕ → ℕ) (j t n : ℕ) : Prop :=
  translation t n (stop t n (h 0)) ≤ 8 ∧
  |(stop t n (h 0) : ℝ) - 2 * (h 0 : ℝ)| ≤ 100 * width (r 0) ∧
  ∀ a : ℕ, a < j →
    |((stop t n (h (a+1)) : ℝ) - (stop t n (h a) : ℝ)) -
      2 * ((h (a+1) : ℝ) - (h a : ℝ))| ≤ 3/5 * width (r a)

/-- The last inverse bit must be O. It is the parity of the initial
forward start n. The set starts imposes count k and the selected node. -/
def stoppedPart (s : ℕ) (r h : ℕ → ℕ) (j k t y : ℕ) : ℝ :=
  ∑ n ∈ (starts s t k y).filter (fun n => n%2 = 1 ∧ tests r h j t n),
    Inverse.factor t n

def meanThrough (s : ℕ) (Y : Finset ℕ) (r h : ℕ → ℕ) (j k m : ℕ) : ℝ :=
  (∑ y ∈ Y, ∑ t ∈ Ico k m, stoppedPart s r h j k t y) / (Y.card : ℝ)

def stopped (s : ℕ) (Y : Finset ℕ) (r h : ℕ → ℕ) (j k : ℕ) : ℝ :=
  sSup (Set.range (meanThrough s Y r h j k))

theorem stoppedPart_le (s : ℕ) (r h : ℕ → ℕ) (j k t y : ℕ) :
    stoppedPart s r h j k t y ≤ nodePart s t k y := by
  unfold stoppedPart nodePart
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun n _ _ => Inverse.factor_nonneg _ _)

theorem meanThrough_le (s : ℕ) (Y : Finset ℕ) (hY : Y.Nonempty)
    (r h : ℕ → ℕ) (j k m : ℕ) (hk : 6 ≤ k) :
    meanThrough s Y r h j k m ≤ sSup (totals s k) := by
  have hb : BddAbove (totals s k) := by
    refine ⟨strip s k + (1:ℝ)/100, ?_⟩
    rintro z ⟨y,m,rfl⟩
    exact finite_terminal s k y m hk
  have hp : (0:ℝ) < Y.card := Nat.cast_pos.mpr (card_pos.mpr hY)
  unfold meanThrough
  rw [div_le_iff₀ hp]
  calc
    _ ≤ ∑ _y ∈ Y, sSup (totals s k) := by
      refine sum_le_sum fun y _ => ?_
      calc
        _ ≤ ∑ t ∈ Ico k m, nodePart s t k y :=
          sum_le_sum fun t _ => stoppedPart_le s r h j k t y
        _ ≤ sSup (totals s k) := le_csSup hb ⟨y,m,rfl⟩
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem stopped_le (s : ℕ) (Y : Finset ℕ) (hY : Y.Nonempty)
    (r h : ℕ → ℕ) (j k : ℕ) (hk : 6 ≤ k) :
    stopped s Y r h j k ≤ sSup (totals s k) := by
  unfold stopped
  apply csSup_le (Set.range_nonempty _)
  rintro z ⟨m,rfl⟩
  exact meanThrough_le s Y hY r h j k m hk

theorem drop_tests (s : ℕ) (Y : Finset ℕ) (hY : Y.Nonempty)
    (r h : ℕ → ℕ) {a j k : ℕ} (haj : a ≤ j) (hk : 6 ≤ k) :
    stopped s Y r h j k ≤ stopped s Y r h a k := by
  have hb : BddAbove (Set.range (meanThrough s Y r h a k)) := by
    refine ⟨sSup (totals s k),?_⟩
    rintro z ⟨m,rfl⟩
    exact meanThrough_le s Y hY r h a k m hk
  unfold stopped
  apply csSup_le (Set.range_nonempty _)
  rintro z ⟨m,rfl⟩
  refine le_trans ?_ (le_csSup hb (show meanThrough s Y r h a k m ∈
    Set.range (meanThrough s Y r h a k) from ⟨m,rfl⟩))
  unfold meanThrough
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine sum_le_sum fun y _ => sum_le_sum fun t _ => ?_
  unfold stoppedPart
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨hm,ho,hz,hw,hi⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hm,ho,hz,hw,fun i hia => hi i (lt_of_lt_of_le hia haj)⟩
  · exact fun n _ _ => Inverse.factor_nonneg _ _

theorem concrete_strips {s k₀ : ℕ} {Y : Finset ℕ} (hY : Y.Nonempty)
    {r h : ℕ → ℕ} {b c : ℕ → ℝ} (hstart : r 0 ≤ k₀) (h₆ : 6 ≤ k₀)
    (H : CheckpointBounds r h
      (fun j => stopped s Y r h j (h j)) (fun j => stopped s Y r h j (r j))
      (stopped s Y r h) b c) :
    StripBound s k₀ := by
  apply strips_of_domination H hstart h₆
  intro j k hk _ _
  exact stopped_le s Y hY r h j k (h₆.trans hk)

end
end CollatzDeltaOne.ShortCut.Average
