import Blocks
import Sharpness
import Recovery

/-!
Sharp uniform widths for the two hypotheses. The counting lemma and sparse
test follow @winsid96, PR 359020 in lefttosolve2/open-math-agents (Apache-2.0).
-/
namespace SatakeBlocks
open Finset
open scoped Classical

lemma count_blocks (P : ℕ → Prop) [DecidablePred P] (d M : ℕ)
    (h : ∀ m ≥ M, ∃ j < d, P (m+j)) (L : ℕ) :
    L ≤ #{m ∈ Ico M (M+d*L) | P m} := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    let t := M+d*L
    obtain ⟨j,hj,hp⟩ := h t (Nat.le_add_right _ _)
    have non : t+j ∉ (Ico M t).filter P := by simp
    have hs : insert (t+j) ((Ico M t).filter P) ⊆ (Ico M (M+d*(L+1))).filter P := by
      intro x hx
      rw [Nat.mul_succ,← Nat.add_assoc]
      change x ∈ (Ico M (t+d)).filter P
      rcases mem_insert.mp hx with e|e
      · rw [e]
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by unfold t; omega,by omega⟩,hp⟩
      · obtain ⟨h₁,h₂⟩ := mem_filter.mp e
        rw [mem_Ico] at h₁
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁.1,by omega⟩,h₂⟩
    have u := card_le_card hs
    rw [card_insert_of_notMem non] at u
    exact (Nat.succ_le_succ ih).trans u


variable {n d : ℕ}

def Sparse (z : Fin n → ℂ) (d : ℕ) : Prop :=
  ∃ C : ℝ, ∀ M : ℕ, ∃ L : ℕ,
    ((Ico M (M + d*L)).filter (fun k => C < ‖tracePower z k‖)).card < L

theorem Sparse.subexp {z : Fin n → ℂ} (h : Sparse z d) : subexpBlocks z d := by
  obtain ⟨C,hC⟩ := h
  intro R hR
  refine ⟨max C 0, fun M => ?_⟩
  have good : ∃ k ≥ M, ∀ j < d, ‖tracePower z (k+j)‖ ≤ C := by
    by_contra! hbad
    obtain ⟨L,hL⟩ := hC M
    exact hL.not_ge (count_blocks (fun k => C < ‖tracePower z k‖) d M hbad L)
  obtain ⟨k,hk,hb⟩ := good
  refine ⟨k,hk,fun j hj => ?_⟩
  exact ((hb j hj).trans (le_max_left _ _)).trans
    (le_mul_of_one_le_right (le_max_right _ _) (one_le_pow₀ hR.le))

theorem subexpBlocks.shorten {z : Fin n → ℂ} {v : ℕ} (h : subexpBlocks z d)
    (hv : v ≤ d) : subexpBlocks z v := by
  intro R hr
  obtain ⟨C,hC⟩ := h R hr
  refine ⟨C, fun M => ?_⟩
  obtain ⟨k,hk,hb⟩ := hC M
  exact ⟨k,hk,fun j hj => hb j (hj.trans_le hv)⟩

/-- Each width succeeds for all unit-product tuples exactly when d ≥ n−1. -/
theorem optimal_unit (n d : ℕ) :
    (∀ z : Fin n → ℂ, (∏ i, ‖z i‖) = 1 →
      subexpBlocks z d → ∀ i, ‖z i‖ = 1) ↔ n-1 ≤ d := by
  constructor
  · intro test
    by_contra! small
    cases n with
    | zero => omega
    | succ m =>
      obtain ⟨z,hp,hbad,hs⟩ := BlockSharpness.unit_sparse_sharpness m (by omega)
      have sparse : Sparse z d := ⟨1,hs d (by omega)⟩
      exact hbad (test z hp sparse.subexp)
  · exact fun h z hp hb => (unit_iff z hp).mp (hb.shorten h)

/-- Pairing the radii makes floor(n/2) necessary and sufficient. -/
theorem optimal_paired (n d : ℕ) :
    (∀ (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)),
      (∀ i, ‖z i‖ * ‖z (σ i)‖ = 1) →
      subexpBlocks z d → ∀ i, ‖z i‖ = 1) ↔ n/2 ≤ d := by
  constructor
  · intro test
    by_contra! small
    obtain ⟨z,σ,hp,hbad,_,hs⟩ := BlockSharpness.paired_sharpness n (by omega)
    have sparse : Sparse z d := ⟨1,hs d small⟩
    exact hbad (test z σ hp sparse.subexp)
  · exact fun h z σ hp hb => (paired_iff z σ hp).mp (hb.shorten h)

#print axioms optimal_unit
#print axioms optimal_paired

/-- Recovery of each individual radius at every starting index is a different
question. A regular polygon forces a full block of n even for unit radii. -/
theorem optimal_recovery (n d : ℕ) (hn : 0 < n) :
    (∀ z : Fin n → ℂ, (∏ i, ‖z i‖) = 1 →
      ∃ A : ℝ, 0 < A ∧ ∀ (k : ℕ) (i : Fin n),
        ∃ j < d, ‖z i‖^(2*k) ≤ A * ‖tracePower z (k+j)‖^2) ↔ n ≤ d := by
  constructor
  · intro test
    by_contra! hsmall
    let ζ := Complex.exp (2 * Real.pi * Complex.I / n)
    have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n hn.ne'
    let z : Fin n → ℂ := fun i => (1 : ℂ) * ζ^(i : ℕ)
    have hunit (i : Fin n) : ‖z i‖ = 1 := by simp [z,norm_pow,hζ.norm'_eq_one hn.ne']
    have hp : (∏ i, ‖z i‖) = 1 := by simp [hunit]
    obtain ⟨A,_,hA⟩ := test z hp
    obtain ⟨j,hj,h⟩ := hA 1 ⟨0,hn⟩
    have hz : tracePower z (1+j) = 0 :=
      BlockSharpness.vanish hζ (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) 1
    rw [hunit, hz] at h
    norm_num at h
  · intro hd z _
    let i : Fin n := ⟨0,hn⟩
    obtain ⟨a,_,hmax⟩ := exists_max_image univ (Recovery.cost z) ⟨i,mem_univ i⟩
    refine ⟨Recovery.cost z a ^ 2, pow_pos (Recovery.cost_pos z a) 2, fun k b => ?_⟩
    obtain ⟨r,hr,h⟩ := Recovery.radius_recovery z b k
    have hw : Recovery.width z ≤ n := by
      exact card_image_le.trans (by simp)
    refine ⟨r,hr.trans_le (hw.trans hd),?_⟩
    have hm := h.trans (mul_le_mul_of_nonneg_right (hmax b (mem_univ b)) (norm_nonneg _))
    rw [Nat.mul_comm, pow_mul, tracePower, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hm 2

#print axioms optimal_recovery
end SatakeBlocks
