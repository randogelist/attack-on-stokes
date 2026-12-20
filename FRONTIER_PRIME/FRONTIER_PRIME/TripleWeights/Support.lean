import FRONTIER_PRIME.Spine.ThreeForms
import FRONTIER_PRIME.Spine.Diagonal

/-! Finite sets of good primes index squarefree integers without multiplicity.
The support is closed under taking subsets, including on the truncation boundary. -/

noncomputable section
namespace FrontierPrime.TW
open scoped Classical
set_option autoImplicit false

def num (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

def Good (m : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Nat.Prime p ∧ ¬ p ∣ m

def family (m J : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (J+1)).powerset.filter (fun s => Good m s ∧ num s ≤ J)

def g (s : Finset ℕ) : ℝ := ∏ p ∈ s, (3:ℝ) / (p:ℝ)
def beta (s : Finset ℕ) : ℝ := ∏ p ∈ s, (3:ℝ) / ((p:ℝ)-3)
def total (m J : ℕ) : ℝ := ∑ s ∈ family m J, beta s

variable {m J : ℕ} {s t : Finset ℕ}

theorem Good.sub (h : Good m s) (h' : t ⊆ s) : Good m t :=
  fun p hp => h p (h' hp)

theorem Good.union (hs : Good m s) (ht : Good m t) : Good m (s ∪ t) := by
  intro p hp
  rcases Finset.mem_union.mp hp with h | h
  · exact hs p h
  · exact ht p h

theorem Good.back (h : Good m s) : (num s).primeFactors = s := by
  unfold num
  apply Nat.primeFactors_prod
  exact fun p hp => (h p hp).1

theorem Good.num_pos (h : Good m s) : 0 < num s :=
  Finset.prod_pos fun p hp => (h p hp).1.pos

theorem Good.large (h : Good m s) (hm : 6 ∣ m) (p : ℕ) (hp : p ∈ s) :
    3 < p := by
  obtain ⟨hpr,hnd⟩ := h p hp
  have hlo := hpr.two_le
  by_contra he
  have : p = 2 ∨ p = 3 := by omega
  apply hnd
  refine dvd_trans ?_ hm
  rcases this with rfl | rfl <;> decide

theorem mem_family : s ∈ family m J ↔ Good m s ∧ num s ≤ J := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => ?_⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, h⟩
  intro p hp
  have hpf : p ∈ (num s).primeFactors := by rwa [h.1.back]
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_mem_primeFactors hpf).trans h.2))

theorem empty_mem (m : ℕ) (hJ : 1 ≤ J) : ∅ ∈ family m J :=
  mem_family.mpr ⟨by simp [Good], by simpa [num] using hJ⟩

theorem num_dvd (hst : s ⊆ t) : num s ∣ num t :=
  Finset.prod_dvd_prod_of_subset s t (fun p => p) hst

theorem down (ht : t ∈ family m J) (hst : s ⊆ t) : s ∈ family m J := by
  obtain ⟨h,hle⟩ := mem_family.mp ht
  exact mem_family.mpr ⟨h.sub hst, (Nat.le_of_dvd h.num_pos (num_dvd hst)).trans hle⟩

theorem num_inj (m J : ℕ) : Set.InjOn num (↑(family m J) : Set (Finset ℕ)) := by
  intro s hs t ht he
  exact (mem_family.mp hs).1.back.symm.trans
    ((congrArg Nat.primeFactors he).trans (mem_family.mp ht).1.back)

theorem num_lcm (hs : Good m s) (ht : Good m t) :
    Nat.lcm (num s) (num t) = num (s ∪ t) := by
  refine Nat.dvd_antisymm (Nat.lcm_dvd (num_dvd Finset.subset_union_left)
    (num_dvd Finset.subset_union_right)) ?_
  have hpos : 0 < Nat.lcm (num s) (num t) :=
    Nat.pos_of_dvd_of_pos (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      (Nat.mul_pos hs.num_pos ht.num_pos)
  have sub : s ∪ t ⊆ (Nat.lcm (num s) (num t)).primeFactors := by
    refine Finset.union_subset ?_ ?_
    · simpa only [hs.back] using
        Nat.primeFactors_mono (Nat.dvd_lcm_left (num s) (num t)) hpos.ne'
    · simpa only [ht.back] using
        Nat.primeFactors_mono (Nat.dvd_lcm_right (num s) (num t)) hpos.ne'
  exact dvd_trans (num_dvd sub) (Nat.prod_primeFactors_dvd _)

theorem Good.g_pos (hs : Good m s) : 0 < g s := by
  unfold g
  refine Finset.prod_pos fun p hp => div_pos (by norm_num) ?_
  exact Nat.cast_pos.mpr (hs p hp).1.pos

theorem Good.beta_pos (hs : Good m s) (hm : 6 ∣ m) : 0 < beta s := by
  unfold beta
  refine Finset.prod_pos fun p hp => div_pos (by norm_num) (sub_pos.mpr ?_)
  exact_mod_cast hs.large hm p hp

theorem total_pos (hm : 6 ∣ m) (hJ : 1 ≤ J) : 0 < total m J := by
  unfold total
  exact Finset.sum_pos (fun _ hs => (mem_family.mp hs).1.beta_pos hm) ⟨∅, empty_mem m hJ⟩

theorem Good.g_cost (hs : Good m s) : 1 ≤ (num s : ℝ) * g s := by
  have hn : (0 : ℝ) < (num s : ℝ) := Nat.cast_pos.mpr hs.num_pos
  have hg : g s = 3 ^ s.card / (num s : ℝ) := by
    unfold g num
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  rw [hg, mul_comm, div_mul_cancel₀ _ hn.ne']
  exact one_le_pow₀ (by norm_num)

end FrontierPrime.TW
end
