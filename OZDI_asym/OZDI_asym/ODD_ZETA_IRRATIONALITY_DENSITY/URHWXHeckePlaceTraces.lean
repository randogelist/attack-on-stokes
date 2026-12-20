import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePlaces

/-!
# WX-01. The first two local traces

The second trace includes both the squares at norm p and two copies
of the parameter at norm p². No unramifiedness assumption is used.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX01.PlaceLog

open NumberField WX02
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private theorem finite_norm (K : Type) [Field K] [NumberField K] (n : ℕ) :
    {v : Place K | Ideal.absNorm v.asIdeal = n}.Finite := by
  refine Set.Finite.of_injOn (f := fun v : Place K => (v, 0)) ?_ ?_ (finite_fiber K n)
  · intro v hv
    change index (v, 0) = n
    simpa only [index, Nat.zero_add, pow_one] using (show Ideal.absNorm v.asIdeal = n from hv)
  · exact fun _ _ _ _ he => congrArg Prod.fst he

def atNorm (K : Type) [Field K] [NumberField K] (n : ℕ) : Finset (Place K) :=
  (finite_norm K n).toFinset

@[simp] theorem mem_atNorm {n : ℕ} {v : Place K} :
    v ∈ atNorm K n ↔ Ideal.absNorm v.asIdeal = n := by simp [atNorm]

private def tag (k : ℕ) : Place K ↪ Place K × ℕ :=
  ⟨fun v => (v, k), fun _ _ h => congrArg Prod.fst h⟩

private theorem tag_apply (k : ℕ) (v : Place K) : tag k v = (v, k) := rfl

private theorem powers_prime (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    powers K p = (atNorm K p).map (tag 0) := by
  apply Finset.ext
  rintro ⟨v, j⟩
  rw [mem_powers, Finset.mem_map]
  constructor
  · intro h
    have hj : j + 1 ≤ 1 := (over_power (x := (v, j)) (m := 1) hp (by rwa [pow_one])).2
    obtain rfl : j = 0 := by omega
    exact ⟨v, mem_atNorm.mpr (by simpa [index] using h), rfl⟩
  · rintro ⟨w, hw, he⟩
    rw [← he]
    simpa [tag_apply, index] using mem_atNorm.mp hw

private theorem powers_square (K : Type) [Field K] [NumberField K] {p : ℕ} (hp : p.Prime) :
    powers K (p ^ 2) = (atNorm K (p ^ 2)).map (tag 0) ∪ (atNorm K p).map (tag 1) := by
  apply Finset.ext
  rintro ⟨v, j⟩
  rw [mem_powers, Finset.mem_union, Finset.mem_map, Finset.mem_map]
  constructor
  · intro h
    have hj : j + 1 ≤ 2 := (over_power hp h).2
    rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
    · exact .inl ⟨v, mem_atNorm.mpr (by simpa [index] using h), rfl⟩
    · have he : Ideal.absNorm v.asIdeal ^ 2 = p ^ 2 := h
      exact .inr ⟨v, mem_atNorm.mpr (Nat.pow_left_injective (by decide : 2 ≠ (0 : ℕ)) he), rfl⟩
  · rintro (⟨w, hw, he⟩ | ⟨w, hw, he⟩)
    · rw [← he]
      simpa [tag_apply, index] using mem_atNorm.mp hw
    · rw [← he]
      change Ideal.absNorm w.asIdeal ^ 2 = p ^ 2
      rw [mem_atNorm.mp hw]

def traceOne (a : Place K → ℂ) (p : ℕ) : ℂ :=
  ∑ v ∈ atNorm K p, a v

def traceTwo (a : Place K → ℂ) (p : ℕ) : ℂ :=
  2 * (∑ v ∈ atNorm K (p ^ 2), a v) + ∑ v ∈ atNorm K p, a v ^ 2

theorem coeff_prime (a : Place K → ℂ) {p : ℕ} (hp : p.Prime) :
    coeff a p = traceOne a p := by
  rw [coeff, powers_prime K hp, Finset.sum_map]
  simp [weight, tag_apply, traceOne]

theorem coeff_square (a : Place K → ℂ) {p : ℕ} (hp : p.Prime) :
    2 * coeff a (p ^ 2) = traceTwo a p := by
  have hd : Disjoint ((atNorm K (p ^ 2)).map (tag 0)) ((atNorm K p).map (tag 1)) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨w, _, he⟩ := Finset.mem_map.mp hy
    exact Nat.one_ne_zero (congrArg Prod.snd he)
  rw [coeff, powers_square K hp, Finset.sum_union hd, Finset.sum_map, Finset.sum_map,
    mul_add, traceTwo]
  apply congrArg₂ (· + ·)
  · simp [weight, tag_apply]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    change 2 * (a v ^ 2 / (((1 : ℕ) : ℂ) + 1)) = a v ^ 2
    norm_num <;> ring

#print axioms coeff_prime
#print axioms coeff_square

end Secondgen.Admission.OddURH.WX01.PlaceLog

end
