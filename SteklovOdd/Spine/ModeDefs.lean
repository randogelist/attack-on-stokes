import Spine.EnergyPair

/-! A finite cosine profile at odd multiples of r and its real modulations. -/

namespace SteklovOdd

open OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

def modeFreq (r l : ℕ) : ℕ := (2 * l + 1) * r

theorem le_modeFreq (r l : ℕ) : r ≤ modeFreq r l :=
  Nat.le_mul_of_pos_left r (Nat.succ_pos _)

noncomputable def modeCoeffs (a : ℕ →₀ ℝ) (f : ℕ → ℕ) (g : ℝ → ℝ) : ℕ →₀ ℝ :=
  ∑ l ∈ a.support, Finsupp.single (f l) (g (a l))

noncomputable def baseMode (r : ℕ) (a : ℕ →₀ ℝ) : TrigPoly :=
  (modeCoeffs a (modeFreq r) id, 0)

noncomputable def cosMode (r : ℕ) (a : ℕ →₀ ℝ) (j : ℕ) : TrigPoly :=
  (modeCoeffs a (fun l => modeFreq r l + j) (fun x => x / 2) +
    modeCoeffs a (fun l => modeFreq r l - j) (fun x => x / 2), 0)

noncomputable def sinMode (r : ℕ) (a : ℕ →₀ ℝ) (j : ℕ) : TrigPoly :=
  (0, modeCoeffs a (fun l => modeFreq r l + j - 1) (fun x => x / 2) +
    modeCoeffs a (fun l => modeFreq r l - j - 1) (fun x => -(x / 2)))

theorem modeCoeffs_sum (a : ℕ →₀ ℝ) (f : ℕ → ℕ) (g : ℝ → ℝ) (w : ℕ → ℝ) :
    (modeCoeffs a f g).sum (fun n x => x * w n) =
      ∑ l ∈ a.support, g (a l) * w (f l) := by
  unfold modeCoeffs
  rw [← Finsupp.sum_finsetSum_index (h := fun n x => x * w n)
    (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  refine Finset.sum_congr rfl ?_
  intro l _
  exact Finsupp.sum_single_index (h := fun n x => x * w n) (zero_mul _)

end SteklovOdd
