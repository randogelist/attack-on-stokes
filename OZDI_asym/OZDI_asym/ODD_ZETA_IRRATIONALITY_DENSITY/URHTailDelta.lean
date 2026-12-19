import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHShift

/-!
# A finite change cannot preserve a vanishing binomial transform

Removing the first entry takes one difference of the transformed sequence.
Induction on the support cutoff therefore reduces to a constant transform.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter
open scoped Topology

theorem finite_delta_zero {d : ℕ → ℂ} (N : ℕ) (hf : ∀ j, N ≤ j → d j = 0)
    (hd : Tendsto (delta d) atTop (𝓝 0)) : d = 0 := by
  induction N generalizing d with
  | zero =>
    funext j
    exact hf j (Nat.zero_le j)
  | succ N ih =>
    have hs : (fun j => d (j + 1)) = 0 :=
      ih (d := fun j => d (j + 1))
        (fun j hj => hf (j + 1) (Nat.succ_le_succ hj)) (by simpa only [Vanishing, Nat.add_comm 1] using Vanishing.shift (f := d) hd 1)
    have hsucc (j : ℕ) : d (j + 1) = 0 := congrFun hs j
    have hc : delta d = fun _ => d 0 := by
      funext k
      rw [delta, Finset.sum_range_succ']
      simp [hsucc]
    rw [hc] at hd
    have hconst : Tendsto (fun _ : ℕ => d 0) atTop (𝓝 (d 0)) := tendsto_const_nhds
    have hzero : d 0 = 0 := tendsto_nhds_unique hconst hd
    funext j
    cases j with
    | zero => exact hzero
    | succ j => exact hsucc j

#print axioms finite_delta_zero

end Secondgen.Admission.OddURH

end
