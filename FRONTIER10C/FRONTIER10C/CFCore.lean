import FRONTIER10C.CFFrozen

namespace FRONTIER10C.DTA
noncomputable section
open Filter Topology
set_option autoImplicit false

def cfStep (k : ℕ) (u : ℝ) : ℝ := ((k : ℝ) + 1 + u)⁻¹

def cfPrefix (a : ℕ → ℕ) (n : ℕ) (x : ℝ) : ℝ :=
  (List.range n).foldr (fun k u => cfStep (a k) u) x

theorem cfPrefix_zero (a : ℕ → ℕ) (x : ℝ) : cfPrefix a 0 x = x := rfl

theorem cfPrefix_succ (a : ℕ → ℕ) (n : ℕ) (x : ℝ) :
    cfPrefix a (n+1) x = cfPrefix a n (cfStep (a n) x) := by
  simp [cfPrefix, List.range_succ, List.foldr_append]

theorem cfStage_eq (a : CFCode) (x : ℝ) (n : ℕ) :
    cfStage a x n = (a.1 : ℝ) + cfPrefix a.2 n x := rfl

theorem cfStep_mem (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cfStep k x ∈ Set.Icc (0 : ℝ) 1 := by
  have h : 1 ≤ (k : ℝ) + 1 + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
  exact ⟨inv_nonneg.mpr (zero_le_one.trans h), inv_le_one_of_one_le₀ h⟩

theorem cfStep_mem_open (k : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    cfStep k x ∈ Set.Ioo (0 : ℝ) 1 := by
  have h : 1 < (k : ℝ) + 1 + x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) k]
  exact ⟨inv_pos.mpr (zero_lt_one.trans h), inv_lt_one_of_one_lt₀ h⟩

theorem cfPrefix_mem (a : ℕ → ℕ) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    cfPrefix a n x ∈ Set.Icc (0 : ℝ) 1 := by
  induction n generalizing x with
  | zero => exact hx
  | succ n ih =>
    rw [cfPrefix_succ]
    exact ih (cfStep_mem _ hx)

def cfShift (a : ℕ → ℕ) (n : ℕ) : ℕ → ℕ := fun i => a (n + i)

theorem cfPrefix_split (a : ℕ → ℕ) (n m : ℕ) (x : ℝ) :
    cfPrefix a (n + m) x = cfPrefix a n (cfPrefix (cfShift a n) m x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    change cfPrefix a (n + m + 1) x = cfPrefix a n (cfPrefix (cfShift a n) (m + 1) x)
    rw [cfPrefix_succ, ih, cfPrefix_succ (cfShift a n)] <;> rfl

theorem cfPrefix_chain (u : ℕ → ℝ) (a : ℕ → ℕ)
    (hu : ∀ n, u n = cfStep (a n) (u (n+1))) (n : ℕ) :
    cfPrefix a n (u n) = u 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cfPrefix_succ, ← hu n, ih]

end
end FRONTIER10C.DTA
