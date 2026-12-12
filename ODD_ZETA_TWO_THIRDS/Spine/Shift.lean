import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# BX02. A common shift of the first surviving grid point

The predicate `grid b t` may include the condition that b belongs to the
chosen finite set of denominators. The input is the first surviving point
of the original family. The same center is used for every denominator.
-/

noncomputable section

namespace OddZetaTwoThirds.Shift

structure GridLaws (grid : ℕ → ℚ → Prop) : Prop where
  reflect : ∀ {b t}, grid b t → grid b (-t)
  translate : ∀ {b t}, grid b t → ∀ k : ℤ, grid b ((k : ℚ) + t)
  disjoint : ∀ {b c t}, grid b t → grid c t → b = c

/-- Minimality concerns the union of all the selected grids. -/
structure First (grid : ℕ → ℚ → Prop) (G : ℕ → ℚ → ℚ) (b₀ : ℕ) (x : ℚ) : Prop where
  mem : grid b₀ x
  pos : 0 < x
  survives : G b₀ x ≠ 0
  earlier : ∀ b t, grid b t → 0 < t → t < x → G b t = 0

def center (n : ℕ) (x : ℚ) : ℤ := ⌊x⌋ - 10 * (n : ℤ)

def anchor (n : ℕ) (x : ℚ) : ℚ := x - (center n x : ℚ)

def symmetrize (G : ℕ → ℚ → ℚ) (h : ℤ) (b : ℕ) (y : ℚ) : ℚ :=
  G b ((h : ℚ) + y) + G b ((h : ℚ) - y)

theorem symmetrize_even (G : ℕ → ℚ → ℚ) (h : ℤ) (b : ℕ) (y : ℚ) :
    symmetrize G h b (-y) = symmetrize G h b y := by
  simp only [symmetrize, sub_neg_eq_add, ← sub_eq_add_neg]
  exact add_comm _ _

/-- Apply this to each row of the simultaneous elimination equations. -/
theorem symmetrize_elimination (B : Finset ℕ) (w : ℕ → ℚ) (G : ℕ → ℚ → ℚ) (h : ℤ)
    (elim : ∀ t, ∑ b ∈ B, w b * G b t = 0) (y : ℚ) :
    ∑ b ∈ B, w b * symmetrize G h b y = 0 := by
  simp only [symmetrize, mul_add, Finset.sum_add_distrib, elim, add_zero]

structure Controlled (grid : ℕ → ℚ → Prop) (G : ℕ → ℚ → ℚ)
    (n b₀ : ℕ) (x : ℚ) : Prop where
  original_lower : 12 * (n : ℚ) < x
  center_lower : 2 * (n : ℚ) ≤ (center n x : ℚ)
  center_upper : (center n x : ℚ) < 2001 * (n : ℚ)
  anchor_lower : 10 * (n : ℚ) < anchor n x
  anchor_upper : anchor n x < 10 * (n : ℚ) + 1
  shifted : First grid (symmetrize G (center n x)) b₀ (anchor n x)
  unique : ∀ b, grid b (anchor n x) → b = b₀
  before : ∀ b y, grid b y → 0 ≤ y → y < anchor n x →
    symmetrize G (center n x) b y = 0
  value : symmetrize G (center n x) b₀ (anchor n x) = G b₀ x

theorem controlled_first {grid : ℕ → ℚ → Prop} {G : ℕ → ℚ → ℚ}
    {n b₀ : ℕ} {x : ℚ} (laws : GridLaws grid) (f : First grid G b₀ x)
    (small : ∀ b t, grid b t → |t| ≤ 12 * (n : ℚ) → G b t = 0)
    (cap : x < 2001 * (n : ℚ)) (nonint : ∀ k : ℤ, x ≠ (k : ℚ)) :
    Controlled grid G n b₀ x := by
  let h := center n x
  let y := anchor n x
  have hn : (1 : ℚ) ≤ n := by
    have hpos : 0 < (n : ℚ) := by linarith only [f.pos, cap]
    have hn' : 0 < n := by exact_mod_cast hpos
    exact_mod_cast (show 1 ≤ n from hn')
  have hx : 12 * (n : ℚ) < x := by
    apply lt_of_not_ge
    intro hle
    exact f.survives (small b₀ x f.mem (by simpa only [abs_of_pos f.pos] using hle))
  have hcast : (h : ℚ) = (⌊x⌋ : ℚ) - 10 * (n : ℚ) := by
    simp [h, center]
  have hfloor : 12 * (n : ℤ) ≤ ⌊x⌋ := by
    apply Int.le_floor.mpr
    simpa using hx.le
  have hlo : 2 * (n : ℚ) ≤ (h : ℚ) := by
    have hh : 12 * (n : ℚ) ≤ (⌊x⌋ : ℚ) := by exact_mod_cast hfloor
    linarith only [hh, hcast]
  have hfrac : (⌊x⌋ : ℚ) < x := lt_of_le_of_ne (Int.floor_le x) (nonint ⌊x⌋).symm
  have hy : y = x - (h : ℚ) := rfl
  have ylo : 10 * (n : ℚ) < y := by linarith only [hfrac, hcast, hy]
  have yhi : y < 10 * (n : ℚ) + 1 := by
    linarith only [Int.lt_floor_add_one x, hcast, hy]
  have ypos : 0 < y := by linarith only [hn, ylo]
  have hhi : (h : ℚ) < 2001 * (n : ℚ) := by linarith only [cap, hy, ypos]
  have ymem : grid b₀ y := by
    have e : y = ((-h : ℤ) : ℚ) + x := by rw [hy, Int.cast_neg]; ring
    rw [e]
    exact laws.translate f.mem (-h)
  -- The initial vanishing interval covers nonpositive arguments.
  have vanish : ∀ b t, grid b t → -(12 * (n : ℚ)) ≤ t → t < x → G b t = 0 := by
    intro b t ht hl hu
    rcases le_or_gt t 0 with ht₀ | ht₀
    · exact small b t ht (abs_le.mpr ⟨hl, by linarith only [hn, ht₀]⟩)
    · exact f.earlier b t ht ht₀ hu
  -- The reflected term vanishes even at the endpoint.
  have minus : ∀ b z, grid b z → 0 ≤ z → z ≤ y → G b ((h : ℚ) - z) = 0 := by
    intro b z hz hz₀ hzy
    apply vanish b _
    · rw [sub_eq_add_neg]
      exact laws.translate (laws.reflect hz) h
    · linarith only [hn, hlo, hzy, yhi]
    · linarith only [hy, ypos, hz₀]
  have before : ∀ b z, grid b z → 0 ≤ z → z < y → symmetrize G h b z = 0 := by
    intro b z hz hz₀ hzy
    have plus : G b ((h : ℚ) + z) = 0 :=
      vanish b _ (laws.translate hz h) (by linarith only [hn, hlo, hz₀])
        (by linarith only [hy, hzy])
    rw [symmetrize, plus, minus b z hz hz₀ hzy.le, zero_add]
  have value : symmetrize G h b₀ y = G b₀ x := by
    have plus : (h : ℚ) + y = x := by linarith only [hy]
    rw [symmetrize, plus, minus b₀ y ymem ypos.le le_rfl, add_zero]
  refine ⟨hx, hlo, hhi, ylo, yhi, ?_, ?_, before, value⟩
  · refine ⟨ymem, ypos, ?_, fun b z hz hz₀ hzy => before b z hz hz₀.le hzy⟩
    exact fun hz => f.survives (value.symm.trans hz)
  · exact fun _ hb => laws.disjoint hb ymem

end OddZetaTwoThirds.Shift

end
