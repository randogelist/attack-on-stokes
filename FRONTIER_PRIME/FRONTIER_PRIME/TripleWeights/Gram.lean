import FRONTIER_PRIME.TripleWeights.Inversion
import FRONTIER_PRIME.TripleWeights.Roots

/-! The exact Gram identity is proved first on prime subsets. The image under
the product map then gives a plan in the original natural-number coordinates. -/

noncomputable section
namespace FrontierPrime.TW
open scoped Classical
set_option autoImplicit false

variable {m J X : ℕ} {s t : Finset ℕ}

private theorem reciprocal_sum (s : Finset ℕ) :
    (∑ l ∈ s.powerset, (beta l)⁻¹) = (g s)⁻¹ := by
  unfold beta g
  simp_rw [← Finset.prod_inv_distrib]
  rw [← Finset.prod_one_add]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [inv_div, inv_div]
  ring

private theorem gram_entry (l s t : Finset ℕ) :
    (beta l)⁻¹ * entry l s * entry l t =
      if l ⊆ s ∩ t then (beta l)⁻¹ * g s * g t else 0 := by
  have he : l ⊆ s ∩ t ↔ l ⊆ s ∧ l ⊆ t :=
    ⟨fun h => ⟨fun _ hp => (Finset.mem_inter.mp (h hp)).1,
       fun _ hp => (Finset.mem_inter.mp (h hp)).2⟩,
      fun h _ hp => Finset.mem_inter.mpr ⟨h.1 hp,h.2 hp⟩⟩
  by_cases h : l ⊆ s <;> by_cases k : l ⊆ t <;> simp [entry, he, h, k]

theorem gram_union (hs : s ∈ family m J) (t : Finset ℕ) :
    g (s ∪ t) = ∑ l ∈ family m J, (beta l)⁻¹ * entry l s * entry l t := by
  have hsub : (family m J).filter (fun l => l ⊆ s ∩ t) = (s ∩ t).powerset := by
    ext l
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨And.right, fun h => ⟨down hs (fun _ hp => (Finset.mem_inter.mp (h hp)).1),h⟩⟩
  have hgood : Good m (s ∩ t) := (mem_family.mp hs).1.sub Finset.inter_subset_left
  have he : g (s ∪ t) * g (s ∩ t) = g s * g t := by
    unfold g
    rw [Finset.prod_union_inter]
  simp_rw [gram_entry]
  rw [← Finset.sum_filter, hsub, ← Finset.sum_mul, ← Finset.sum_mul,
    reciprocal_sum, mul_assoc, ← he, mul_comm (g (s ∪ t)), ← mul_assoc,
    inv_mul_cancel₀ hgood.g_pos.ne', one_mul]

theorem six_dvd (a b : ℕ) : 6 ∣ 6*a*b*(b+1) :=
  ⟨a*b*(b+1), by ring⟩

theorem form_density (a b : ℕ) (hs : Good (6*a*b*(b+1)) s)
    (ht : Good (6*a*b*(b+1)) t) :
    residueDensity a b (num s) (num t) = g (s ∪ t) := by
  unfold residueDensity
  rw [num_lcm hs ht]
  exact root_density a b (s ∪ t) (hs.union ht)

def plan (hm : 6 ∣ m) (hJ : 1 ≤ J) (hx : J ^ 20 ≤ X) : Plan X where
  D := (family m J).image num
  w := fun d => coef m J d.primeFactors
  one := Finset.mem_image.mpr ⟨∅, empty_mem m hJ, by simp [num]⟩
  normalize := by rw [Nat.primeFactors_one, coef_unit hm hJ]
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
    exact coef_bound hm hJ hs

theorem lift_sum (m J : ℕ) (f : Finset ℕ → ℝ) :
    (∑ d ∈ (family m J).image num, f d.primeFactors) = ∑ s ∈ family m J, f s := by
  rw [Finset.sum_image (num_inj m J)]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [(mem_family.mp hs).1.back]

theorem lift_total (m J : ℕ) :
    (∑ d ∈ (family m J).image num, beta d.primeFactors) = total m J :=
  lift_sum m J beta

def diagonal (a b : ℕ) (hJ : 1 ≤ J) (hx : J ^ 20 ≤ X) :
    Diagonal (plan (six_dvd a b) hJ hx) (residueDensity a b)
      (fun l => beta l.primeFactors) where
  T := fun l d => entry l.primeFactors d.primeFactors
  pos := by
    intro l hl
    change l ∈ (family (6*a*b*(b+1)) J).image num at hl
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hl
    rw [(mem_family.mp hs).1.back]
    exact (mem_family.mp hs).1.beta_pos (six_dvd a b)
  gram := by
    intro d hd e he
    change d ∈ (family (6*a*b*(b+1)) J).image num at hd
    change e ∈ (family (6*a*b*(b+1)) J).image num at he
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp he
    have hsg := (mem_family.mp hs).1
    have htg := (mem_family.mp ht).1
    rw [form_density a b hsg htg, hsg.back, htg.back, gram_union hs t]
    exact (lift_sum (6*a*b*(b+1)) J
      (fun l => (beta l)⁻¹ * entry l s * entry l t)).symm
  weighted_sq := by
    intro l hl
    change l ∈ (family (6*a*b*(b+1)) J).image num at hl
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hl
    dsimp only [plan]
    rw [(mem_family.mp hs).1.back, lift_total]
    have he := lift_sum (6*a*b*(b+1)) J
      (fun t => coef (6*a*b*(b+1)) J t * entry s t)
    exact (congrArg (fun x : ℝ => x ^ 2) he).trans (transform_sq hs)

theorem plan_form (a b : ℕ) (hJ : 1 ≤ J) (hx : J ^ 20 ≤ X) :
    sieveForm (plan (six_dvd a b) hJ hx).D (plan (six_dvd a b) hJ hx).w
      (residueDensity a b) = 1 / total (6*a*b*(b+1)) J := by
  rw [(diagonal a b hJ hx).form_eq]
  exact congrArg (fun x : ℝ => 1 / x) (lift_total (6*a*b*(b+1)) J)

end FrontierPrime.TW
end
