import FRONTIER_PRIME.TripleWeights.Support

/-! Local factors for the split-prime sieve. Keeping even m removes the
singular prime 2. Prime 3 is part of the support whenever it does not divide m. -/

noncomputable section
namespace FrontierPrime.SW
open FrontierPrime.TW
set_option autoImplicit false

def splitG (s : Finset ℕ) : ℝ := ∏ p ∈ s, ((p : ℝ) - 1)⁻¹
def splitBeta (s : Finset ℕ) : ℝ := ∏ p ∈ s, ((p : ℝ) - 2)⁻¹
def splitMass (m J : ℕ) : ℝ := ∑ s ∈ family m J, splitBeta s

variable {m J : ℕ} {s : Finset ℕ}

theorem good_gt_two (hs : Good m s) (hm : 2 ∣ m) (p : ℕ) (hp : p ∈ s) : 2 < p := by
  obtain ⟨hprime,hnd⟩ := hs p hp
  have hne : p ≠ 2 := by
    intro he
    subst p
    exact hnd hm
  exact lt_of_le_of_ne hprime.two_le (Ne.symm hne)

theorem splitG_pos (hs : Good m s) : 0 < splitG s := by
  unfold splitG
  refine Finset.prod_pos fun p hp => inv_pos.mpr (sub_pos.mpr ?_)
  exact_mod_cast (hs p hp).1.one_lt

theorem splitBeta_pos (hs : Good m s) (hm : 2 ∣ m) : 0 < splitBeta s := by
  unfold splitBeta
  refine Finset.prod_pos fun p hp => inv_pos.mpr (sub_pos.mpr ?_)
  exact_mod_cast good_gt_two hs hm p hp

theorem splitMass_pos (hm : 2 ∣ m) (hJ : 1 ≤ J) : 0 < splitMass m J := by
  unfold splitMass
  exact Finset.sum_pos (fun _ hs => splitBeta_pos (mem_family.mp hs).1 hm)
    ⟨∅, empty_mem m hJ⟩

theorem splitG_cost (hs : Good m s) : 1 ≤ (num s : ℝ) * splitG s := by
  unfold num splitG
  rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
  calc
    (1 : ℝ) = ∏ _p ∈ s, (1 : ℝ) := by simp
    _ ≤ _ := by
      refine Finset.prod_le_prod (by intros; norm_num) ?_
      intro p hp
      have h : (1 : ℝ) < p := by exact_mod_cast (hs p hp).1.one_lt
      rw [← div_eq_mul_inv]
      exact (le_div_iff₀ (sub_pos.mpr h)).mpr (by linarith)

end FrontierPrime.SW
end
