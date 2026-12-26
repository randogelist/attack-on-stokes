import RHRedPrimeRoot.RRProfile.BX22.Spine.Extraction

/-! The original normalized SOLOBOLO tails and their triangular matrix. -/
set_option autoImplicit false
noncomputable section

namespace RHRedPrimeRoot.RRProfile.BX22

def tail (p k : ℕ) : ℝ := ∑' m : ℕ, 1 / ((↑(m + (k + 1)) : ℝ) ^ p)

def u (p k : ℕ) : ℝ := tail p k / tail p 0

theorem tail_pos {p : ℕ} (hp : 1 < p) (k : ℕ) : 0 < tail p k := by
  have hs : Summable (fun m : ℕ => 1 / ((↑(m + (k + 1)) : ℝ) ^ p)) :=
    (summable_nat_add_iff (f := fun m : ℕ => 1 / (m : ℝ) ^ p) (k + 1)).mpr
      (Real.summable_one_div_nat_pow.mpr hp)
  exact hs.tsum_pos (fun _ => by positivity) 0 (by positivity)

theorem u_pos {p : ℕ} (hp : 1 < p) (k : ℕ) : 0 < u p k :=
  div_pos (tail_pos hp k) (tail_pos hp 0)

def mixing (p n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => if i ≤ j then
    (j.val.choose i.val : ℝ) *
      ∑ l ∈ Finset.range (j.val - i.val + 1),
        (-1 : ℝ)^l * ((j.val - i.val).choose l : ℝ) * u p (i.val+l)
    else 0

theorem mixing_diag (p n : ℕ) (i : Fin (n+1)) : mixing p n i i = u p i.val := by
  simp [mixing, Finset.sum_range_one]

theorem mixing_det (p n : ℕ) : (mixing p n).det = ∏ i : Fin (n+1), u p i.val := by
  have hu : (mixing p n).IsUpperTriangular := by
    intro i j h
    change j < i at h
    simp [mixing, not_le_of_gt h]
  rw [Matrix.det_of_isUpperTriangular hu]
  exact Finset.prod_congr rfl fun i _ => mixing_diag p n i

theorem mixing_isUnit {p : ℕ} (hp : 1 < p) (n : ℕ) : IsUnit (mixing p n).det := by
  rw [mixing_det]
  exact isUnit_iff_ne_zero.mpr
    (ne_of_gt (Finset.prod_pos fun i _ => u_pos hp i.val))

end RHRedPrimeRoot.RRProfile.BX22
end
