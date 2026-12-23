import FRONTIER10B.Spine.C10Atoms
import FRONTIER10B.Spine.C10Stability

/-! Reuse a single rational atomic list on every eligible smaller grid.
Only the coefficient size bound and acceptance of that list are needed. -/
set_option autoImplicit false
namespace FRONTIER10B.C10

open URHConditional URHConditional.Registry URHConditional.StageOne

variable {m n r : ℕ} {p : Atoms r}

theorem transfer {τ : ℚ} (u : Row) (hs : Size u) (hn : u.cutoff ≤ n)
    (hnm : n ≤ m) (ht : 0 ≤ τ) (hp : Accept u.code m τ p) :
    Accept u.code n (2+τ) p := by
  have hn2 : 2 ≤ n := (max_le_iff.mp hn).1
  have hn0 : 0 < n := by omega
  refine ⟨hn0,hp.2.1,?_⟩
  intro i
  let j : Fin m := ⟨i.val, lt_of_lt_of_le i.isLt hnm⟩
  have he : |sample u.code m i.val - model p i.val| ≤ τ / (m : ℚ)^3 := hp.2.2 j
  have hle : (n : ℚ) ≤ m := by exact_mod_cast hnm
  have hτ : τ / (m : ℚ)^3 ≤ τ / (n : ℚ)^3 :=
    div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_left₀ (by positivity) hle 3)
  rw [add_div]
  exact (abs_sub_le _ (sample u.code m i.val) _).trans
    (add_le_add (uniform_compare u hs hn hnm i.val) (he.trans hτ))

theorem through (u : Row) (hs : Size u) (hn : u.cutoff ≤ n) (hnm : n ≤ m)
    (hp : Accept u.code m 2 p) :
    Margin u.code n (3/11) ∧ Pass u.code n := by
  have h := transfer (τ := 2) u hs hn hnm (by norm_num) hp
  have h' : Margin u.code n (3/11) := by
    rw [show (3:ℚ)/11 = 1 - 2*(2+2)/11 by norm_num]
    exact margin_of_accept (by norm_num) h
  exact ⟨h', pass_of_margin h.1 (by norm_num) h'⟩

theorem tight_through (u : Row) (hs : Size u) (hn : u.cutoff ≤ n) (hnm : n ≤ m)
    (hp : Accept u.code m 1 p) :
    Margin u.code n (5/11) ∧ Pass u.code n := by
  have h := transfer (τ := 1) u hs hn hnm (by norm_num) hp
  have h' : Margin u.code n (5/11) := by
    rw [show (5:ℚ)/11 = 1 - 2*(2+1)/11 by norm_num]
    exact margin_of_accept (by norm_num) h
  exact ⟨h', pass_of_margin h.1 (by norm_num) h'⟩

end FRONTIER10B.C10

namespace FRONTIER10B
open URHConditional URHConditional.Registry URHConditional.StageOne
open C10

/-- Every accepted list certifies the original rational LDLᵀ goal. -/
theorem pass_of_check {r m : ℕ} {c : Code} {p : Atoms r} (h : check c m 2 p = true) :
    Pass c m := (check_sound h).2

/-- A single list gives a uniform margin on the entire eligible interval. -/
theorem pass_through (u : Row) (hs : Size u) {n m r : ℕ} {p : Atoms r}
    (hn : u.cutoff ≤ n) (hnm : n ≤ m) (h : check u.code m 2 p = true) :
    Margin u.code n (3/11) ∧ Pass u.code n :=
  through u hs hn hnm ((check_iff u.code m 2 p).mp h)

end FRONTIER10B
