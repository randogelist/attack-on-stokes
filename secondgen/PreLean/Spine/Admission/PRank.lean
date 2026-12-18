import PreLean.Spine.Admission.PAtoms
import PreLean.Foundations.A5ExponentialLogSeparation
import Mathlib.RingTheory.Artinian.Module

/-!
# Separation and a finite cutoff for GP features

The sign of each logarithmic power is absorbed into its coefficient before
applying A5. The kernels of successive row restrictions form a descending
chain on the finite coordinate space, so one prefix suffices for every vector.
-/

noncomputable section

namespace Secondgen.Admission

open Secondgen.Foundations

/-- A5 separates GP features on any infinite set of Dirichlet indices. -/
theorem gp_separation_on (I : Finset Index) (c : Index → ℝ) (U : Set ℕ) (hU : U.Infinite)
    (hz : ∀ n : ℕ, n + 1 ∈ U → (∑ i ∈ I, c i * GP.feature i.1 i.2 n) = 0) :
    ∀ i ∈ I, c i = 0 := by
  let α (i : Index) : ℝ := ((2 * i.1 : ℕ) : ℝ)
  let d (i : Index) := c i * (-1 : ℝ) ^ i.2
  have hd : A5.DistinctPair I α Prod.snd := by
    intro i _ j _ hij h
    apply hij
    apply Prod.ext
    · have he : ((2 * i.1 : ℕ) : ℝ) = ((2 * j.1 : ℕ) : ℝ) := congrArg Prod.fst h
      have he' : 2 * i.1 = 2 * j.1 := by exact_mod_cast he
      omega
    · exact congrArg (fun x : ℝ × ℕ => x.2) h
  have hv : A5.VanishesOnUnboundedRows I d α Prod.snd U := by
    refine ⟨hU, ?_⟩
    intro n hmem hn
    cases n with
    | zero => omega
    | succ k =>
      unfold A5.row
      rw [← hz k hmem]
      refine Finset.sum_congr rfl ?_
      intro i _
      have hk : 0 < (k : ℝ) + 1 := by positivity
      simp only [d, α, A5.decay, GP.feature, Nat.cast_succ, neg_mul,
        Real.exp_neg, Real.exp_nat_mul, Real.exp_log hk, div_eq_mul_inv]
      rw [neg_pow (Real.log ((k : ℝ) + 1)) i.2]
      ring
  intro i hi
  exact (mul_eq_zero.mp (A5.separation hd hv i hi)).resolve_right
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

theorem gp_separation (I : Finset Index) (c : Index → ℝ)
    (hz : ∀ n : ℕ, (∑ i ∈ I, c i * GP.feature i.1 i.2 n) = 0) :
    ∀ i ∈ I, c i = 0 :=
  gp_separation_on I c Set.univ Set.infinite_univ (fun n _ => hz n)

private def gpKernel (I : Finset Index) (N : ℕ) : Submodule ℝ (I → ℝ) where
  carrier := {x | ∀ n < N, (∑ i ∈ I.attach, x i * GP.feature i.1.1 i.1.2 n) = 0}
  zero_mem' := by
    intro n _
    simp
  add_mem' := by
    intro x y hx hy n hn
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hx n hn, hy n hn, add_zero]
  smul_mem' := by
    intro a x hx n hn
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hx n hn, mul_zero]

private theorem mem_gpKernel_iff (I : Finset Index) (c : Index → ℝ) (N : ℕ) :
    (fun i : I => c i) ∈ gpKernel I N ↔
      ∀ n < N, (∑ i ∈ I, c i * GP.feature i.1 i.2 n) = 0 := by
  constructor
  · intro h n hn
    rw [← Finset.sum_attach]
    exact h n hn
  · intro h n hn
    exact (I.sum_attach (fun i => c i * GP.feature i.1 i.2 n)).trans (h n hn)

theorem exists_gp_cutoff (I : Finset Index) :
    ∃ N : ℕ, ∀ c : Index → ℝ, (∃ i ∈ I, c i ≠ 0) → 0 < GP.gramQuadratic N I c := by
  obtain ⟨_, ⟨N, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal
    (Set.range (gpKernel I)) (Set.range_nonempty _)
  refine ⟨N, ?_⟩
  rintro c ⟨i, hi, hci⟩
  have hrow : ∃ n < N, (∑ j ∈ I, c j * GP.feature j.1 j.2 n) ≠ 0 := by
    by_contra h
    have hmem : (fun j : I => c j) ∈ gpKernel I N := by
      apply (mem_gpKernel_iff I c N).mpr
      intro n hn
      by_contra hne
      exact h ⟨n, hn, hne⟩
    apply hci
    refine gp_separation I c ?_ i hi
    intro n
    let M := max N (n + 1)
    have hle : gpKernel I M ≤ gpKernel I N := by
      intro x hx k hk
      exact hx k (hk.trans_le (le_max_left N (n + 1)))
    have heq : gpKernel I M = gpKernel I N := by
      by_contra hne
      exact hmin _ ⟨M, rfl⟩ (lt_of_le_of_ne hle hne)
    have hmem' : (fun j : I => c j) ∈ gpKernel I M := heq.symm ▸ hmem
    exact (mem_gpKernel_iff I c M).mp hmem' n
      ((Nat.lt_succ_self n).trans_le (le_max_right N (n + 1)))
  obtain ⟨n, hn, hne⟩ := hrow
  unfold GP.gramQuadratic
  exact Finset.sum_pos' (fun k _ => mul_nonneg (GP.weight_nonneg k) (sq_nonneg _))
    ⟨n, Finset.mem_range.mpr hn, mul_pos (GP.weight_pos n) (sq_pos_of_ne_zero hne)⟩

end Secondgen.Admission
