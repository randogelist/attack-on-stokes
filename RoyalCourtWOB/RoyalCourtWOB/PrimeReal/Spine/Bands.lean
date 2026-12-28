import RoyalCourtWOB.PrimeReal.Spine.RootBoundary

/-!
BX31. Pass from the dyadic prime estimates to the cardinalities needed
for the reserve. Each large block has room for a filler set, a marker
candidate and a separate unused root.
-/
namespace RoyalCourtWOB.PrimeReal

set_option autoImplicit false

def PrimeEstimates : Prop :=
  ∀ R : ℕ, 2^20 ≤ R → CountInputs R (Nat.log 2 R)

namespace PrimeEstimates

private theorem countAt (h : PrimeEstimates) {R : ℕ} (hR : 2^20 ≤ R) :
    7 * Real.sqrt R - 1 ≤ ((rootBlock R).card : ℝ) ∧
      7167 ≤ (rootBlock R).card := by
  have hr : R ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hR)
  have ht : 20 ≤ Nat.log 2 R := Nat.le_log_of_pow_le (by norm_num) hR
  obtain ⟨ha,hb,hc⟩ := BX31_count hR ht (Nat.pow_log_le_self 2 hr) (h R hR)
  exact ⟨hb.trans ha,hc⟩

theorem small (h : PrimeEstimates) {R : ℕ} (hR : 2^20 ≤ R) :
    7167 ≤ (rootBlock R).card :=
  (countAt h hR).2

theorem twice (h : PrimeEstimates) (k : ℕ) :
    2^17 + 2^17 + 2 ≤ (rootBlock (blockEnd k)).card := by
  have hb : 2^50 ≤ blockEnd k := by
    unfold blockEnd
    have hp : 0 < (16 : ℕ)^k := by positivity
    have hone : 1 ≤ (16 : ℕ)^k := hp
    simpa only [mul_one] using Nat.mul_le_mul_left (2^50) hone
  have hr : 2^20 ≤ blockEnd k := le_trans (by norm_num) hb
  have hs : (2 : ℝ)^25 ≤ Real.sqrt (blockEnd k) := by
    apply Real.le_sqrt_of_sq_le
    have he : (2 : ℝ)^50 ≤ (blockEnd k : ℝ) := by exact_mod_cast hb
    exact le_trans (by norm_num) he
  have hn : (((2 : ℕ)^17 + 2^17 + 2 : ℕ) : ℝ) ≤ 7 * (2 : ℝ)^25 - 1 := by norm_num
  have ht : 7 * (2 : ℝ)^25 - 1 ≤ 7 * Real.sqrt (blockEnd k) - 1 := by
    linarith only [hs]
  exact_mod_cast hn.trans (ht.trans (countAt h hr).1)

theorem carve (S : Finset ℕ) (hl : 2^17 + 2 ≤ S.card) :
    ∃ (s : Finset ℕ) (u v : ℕ), s ⊆ S ∧ s.card = 2^17 ∧
      u ∈ S ∧ u ∉ s ∧ v ∈ S ∧ v ∉ s ∧
      u ≠ v := by
  have hb : 2^17 ≤ S.card := by omega
  obtain ⟨s,hs,hc⟩ := Finset.exists_subset_card_eq hb
  have hu : s.card < S.card := by omega
  obtain ⟨u,hu,hus⟩ := Finset.exists_mem_notMem_of_card_lt_card hu
  have hv : (insert u s).card < S.card := by
    rw [Finset.card_insert_of_notMem hus]
    omega
  obtain ⟨v,hv,hvs⟩ := Finset.exists_mem_notMem_of_card_lt_card hv
  exact ⟨s,u,v,hs,hc,hu,hus,hv,
    fun he => hvs (Finset.mem_insert.mpr (Or.inr he)),
    fun he => hvs (Finset.mem_insert.mpr (Or.inl he.symm))⟩

theorem slices (h : PrimeEstimates) (k : ℕ) :
    ∃ (s : Finset ℕ) (u v : ℕ), s ⊆ rootBlock (blockEnd k) ∧ s.card = 2^17 ∧
      u ∈ rootBlock (blockEnd k) ∧ u ∉ s ∧ v ∈ rootBlock (blockEnd k) ∧ v ∉ s ∧
      u ≠ v := by
  apply carve
  have hl := h.twice k
  omega

end PrimeEstimates
end RoyalCourtWOB.PrimeReal
