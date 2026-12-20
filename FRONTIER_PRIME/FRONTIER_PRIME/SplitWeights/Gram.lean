import FRONTIER_PRIME.SplitWeights.Arithmetic
import FRONTIER_PRIME.SplitWeights.Inversion
import FRONTIER_PRIME.TripleWeights.Gram

/-! Exact diagonal form of the inverse totient kernel, including lcm(d,e)
larger than the support cutoff. Every subset of the intersection stays inside the support. -/

noncomputable section
namespace FrontierPrime.SW
open FrontierPrime.TW
open scoped Classical
set_option autoImplicit false

variable {m J X : ℕ} {s t : Finset ℕ}

private theorem split_reciprocal (s : Finset ℕ) :
    (∑ l ∈ s.powerset, (splitBeta l)⁻¹) = (splitG s)⁻¹ := by
  unfold splitBeta splitG
  simp_rw [Finset.prod_inv_distrib, inv_inv]
  rw [← Finset.prod_one_add (f := fun p : ℕ => (p : ℝ) - 2)]
  refine Finset.prod_congr rfl fun p _ => ?_
  ring

private theorem split_gram_entry (l s t : Finset ℕ) :
    (splitBeta l)⁻¹ * splitEntry l s * splitEntry l t =
      if l ⊆ s ∩ t then (splitBeta l)⁻¹ * splitG s * splitG t else 0 := by
  have he : l ⊆ s ∩ t ↔ l ⊆ s ∧ l ⊆ t :=
    ⟨fun h => ⟨fun _ hp => (Finset.mem_inter.mp (h hp)).1,
       fun _ hp => (Finset.mem_inter.mp (h hp)).2⟩,
      fun h _ hp => Finset.mem_inter.mpr ⟨h.1 hp,h.2 hp⟩⟩
  by_cases h : l ⊆ s <;> by_cases k : l ⊆ t <;> simp [splitEntry, he, h, k]

theorem split_gram_union (hs : s ∈ family m J) (t : Finset ℕ) :
    splitG (s ∪ t) = ∑ l ∈ family m J, (splitBeta l)⁻¹ * splitEntry l s * splitEntry l t := by
  have hsub : (family m J).filter (fun l => l ⊆ s ∩ t) = (s ∩ t).powerset := by
    ext l
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨down hs (fun _ hp => (Finset.mem_inter.mp (h hp)).1),h⟩⟩
  have hgood : Good m (s ∩ t) := (mem_family.mp hs).1.sub Finset.inter_subset_left
  have he : splitG (s ∪ t) * splitG (s ∩ t) = splitG s * splitG t := by
    unfold splitG
    rw [Finset.prod_union_inter]
  simp_rw [split_gram_entry]
  rw [← Finset.sum_filter, hsub, ← Finset.sum_mul, ← Finset.sum_mul,
    split_reciprocal, mul_assoc, ← he, mul_comm (splitG (s ∪ t)), ← mul_assoc,
    inv_mul_cancel₀ (splitG_pos hgood).ne', one_mul]

def splitPlan (hm : 2 ∣ m) (hJ : 1 ≤ J) (hx : J ^ 20 ≤ X) : Plan X where
  D := (family m J).image num
  w := fun d => splitCoef m J d.primeFactors
  one := Finset.mem_image.mpr ⟨∅, empty_mem m hJ, by simp [num]⟩
  normalize := by rw [Nat.primeFactors_one, split_unit hm hJ]
  level := J
  size := hx
  support := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨(mem_family.mp hs).1.num_pos, (mem_family.mp hs).2⟩
  coeff := by
    intro d hd
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hd
    rw [(mem_family.mp hs).1.back]
    exact split_bound hm hJ hs

theorem split_lift_total (m J : ℕ) :
    (∑ d ∈ (family m J).image num, splitBeta d.primeFactors) = splitMass m J :=
  lift_sum m J splitBeta

def splitDiagonal (hm : 2 ∣ m) (hJ : 1 ≤ J) (hx : J ^ 20 ≤ X) :
    Diagonal (splitPlan hm hJ hx) splitDensity
      (fun l => splitBeta l.primeFactors) where
  T := fun l d => splitEntry l.primeFactors d.primeFactors
  pos := by
    intro l hl
    change l ∈ (family m J).image num at hl
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hl
    rw [(mem_family.mp hs).1.back]
    exact splitBeta_pos (mem_family.mp hs).1 hm
  gram := by
    intro d hd e he
    change d ∈ (family m J).image num at hd
    change e ∈ (family m J).image num at he
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    have hsg := (mem_family.mp hs).1
    have htg := (mem_family.mp ht).1
    have hdens : splitDensity (num s) (num t) = splitG (s ∪ t) := density_union hsg htg
    rw [hdens, hsg.back, htg.back, split_gram_union hs t]
    exact (lift_sum m J
      (fun l => (splitBeta l)⁻¹ * splitEntry l s * splitEntry l t)).symm
  weighted_sq := by
    intro l hl
    change l ∈ (family m J).image num at hl
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hl
    dsimp only [splitPlan]
    rw [(mem_family.mp hs).1.back, split_lift_total]
    have he := lift_sum m J
      (fun t => splitCoef m J t * splitEntry s t)
    exact (congrArg (fun x : ℝ => x ^ 2) he).trans (split_transform_sq hs)

theorem split_plan_form (hm : 2 ∣ m) (hJ : 1 ≤ J) (hx : J ^ 20 ≤ X) :
    sieveForm (splitPlan hm hJ hx).D (splitPlan hm hJ hx).w
      splitDensity = 1 / splitMass m J := by
  rw [(splitDiagonal hm hJ hx).form_eq]
  exact congrArg (fun x : ℝ => 1 / x) (split_lift_total m J)

end FrontierPrime.SW
end
