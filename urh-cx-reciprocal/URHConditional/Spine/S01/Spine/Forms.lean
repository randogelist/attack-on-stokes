import URHConditional.Spine.S01.Spine.Eliminate
import URHConditional.main
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The exact Part A criterion, with no factorization premise. -/
set_option autoImplicit false
namespace URHConditional.S01Core

def form (c : Code) (m : ℕ) (v : Fin m → ℚ) : ℚ :=
  ∑ i : Fin m, ∑ j : Fin m, v i * grid c m i.val j.val * v j

def Strict (c : Code) (m : ℕ) : Prop :=
  0 < m ∧ ∀ v : Fin m → ℚ, v ≠ 0 → 0 < form c m v

theorem strict_of_pass {c : Code} {m : ℕ} (hp : Pass c m) : Strict c m := by
  obtain ⟨hm, L, D, unit, upper, piv, prod⟩ := hp
  refine ⟨hm, ?_⟩
  intro v hv
  let f (k i : Fin m) := v i * L i k
  have ent (i j : Fin m) :
      v i * grid c m i.val j.val * v j = ∑ k, D k * f k i * f k j := by
    rw [prod i j, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [f]
    ring
  have row (i : Fin m) :
      (∑ j, v i * grid c m i.val j.val * v j) =
        ∑ k, D k * f k i * (∑ j, f k j) := by
    simp_rw [ent]
    rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
  have eq : form c m v = ∑ k, D k * (∑ i, f k i)^2 := by
    unfold form
    simp_rw [row]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, pow_two, mul_assoc]
  let S := Finset.univ.filter (fun i : Fin m => v i ≠ 0)
  have ne : S.Nonempty := by
    by_contra h
    apply hv
    funext i
    change v i = 0
    by_contra hi
    exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let k := S.max' ne
  have hk : v k ≠ 0 := (Finset.mem_filter.mp (S.max'_mem ne)).2
  have nz : (∑ i, f k i) ≠ 0 := by
    rw [Finset.sum_eq_single k]
    · simpa only [f, unit k, mul_one] using hk
    · intro i _ hne
      by_cases hi : v i = 0
      · simp [f, hi]
      · have mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
        have hle : i ≤ k := Finset.le_max' S i mem
        simp [f, upper i k (lt_of_le_of_ne hle hne)]
    · intro h
      exact (h (Finset.mem_univ _)).elim
  rw [eq]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (piv j).le (sq_nonneg _))
    ⟨k, Finset.mem_univ _, mul_pos (piv k) (sq_pos_of_ne_zero nz)⟩

theorem pass_iff_strict (c : Code) (m : ℕ) : Pass c m ↔ Strict c m :=
  ⟨strict_of_pass, fun q => pass_of_positive c m q.1 q.2⟩

theorem partA_iff_strict (C : ℕ → Code) :
    PartA C ↔ ∀ r M : ℕ, ∃ m : ℕ, M ≤ m ∧ Strict (C r) m := by
  constructor
  · intro h r M
    obtain ⟨m, hm, p⟩ := h r M
    exact ⟨m, hm, strict_of_pass p⟩
  · intro h r M
    obtain ⟨m, hm, p⟩ := h r M
    exact ⟨m, hm, (pass_iff_strict _ _).mpr p⟩

end URHConditional.S01Core

#print axioms URHConditional.S01Core.pass_iff_strict
#print axioms URHConditional.S01Core.partA_iff_strict
