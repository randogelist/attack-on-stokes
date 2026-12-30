import CollatzDeltaOne.ShortCut.Prefix.Spine.Transfer

/-! The block index is the only universal input. Both the search over j
and the ordinary time horizon are bounded before any orbits are tested. -/
namespace CollatzDeltaOne.ShortCut.Prefix
open Finset Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 1050000

def checkBlock (c : Counter) (m r : ℕ) : Bool :=
  decide (0 < ((range (16*r+1)).filter fun j =>
    r ≤ j ∧ 2^j ≤ m * c (2^j) (32*r)).card)

theorem checkBlock_iff (c : Counter) (m r : ℕ) :
    checkBlock c m r = true ↔
      ∃ j : ℕ, r ≤ j ∧ j ≤ 16*r ∧ 2^j ≤ m * c (2^j) (32*r) := by
  rw [checkBlock, decide_eq_true_eq, card_pos]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨hu,hl,hc⟩ := mem_filter.mp hj
    exact ⟨j,hl,Nat.le_of_lt_succ (mem_range.mp hu),hc⟩
  · rintro ⟨j,hl,hu,hc⟩
    exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hu),hl,hc⟩⟩

def Blocks (c : Counter) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ r : ℕ, checkBlock c m r = true

def Fast (c : Counter) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ d : ℕ, ∃ j : ℕ, d ≤ j ∧ 2^j ≤ m * c (2^j) (32*j)

private theorem one_mem (r : ℕ) : 1 ∈ witnessed (2^r) (32*r) := by
  apply (mem_witnessed _ _ _).mpr
  exact ⟨mem_Icc.mpr ⟨le_rfl,pow_pos (by decide : 0 < (2:ℕ)) r⟩,0,mem_range.mpr (by omega),rfl⟩

theorem all_one (r : ℕ) : 0 < allStarts (2^r) (32*r) := by
  unfold allStarts
  exact card_pos.mpr ⟨1,one_mem r⟩

theorem odd_one (r : ℕ) : 0 < oddStarts (2^r) (32*r) := by
  unfold oddStarts
  apply card_pos.mpr
  refine ⟨1,mem_filter.mpr ⟨?_,by decide⟩⟩
  apply (mem_witnessed _ _ _).mpr
  exact ⟨mem_Icc.mpr ⟨le_rfl,mul_pos (by decide : 0 < (2:ℕ)) (pow_pos (by decide : 0 < (2:ℕ)) r)⟩,0,mem_range.mpr (by omega),rfl⟩

/-- Finitely many small blocks may be absorbed into the same multiplier
using only the successful start 1 at time 0. -/
theorem blocks_of_sum {c : Counter} {δ : ℝ} (hd : 0 < δ)
    (h1 : ∀ r : ℕ, 0 < c (2^r) (32*r))
    (hs : ∀ᶠ r : ℕ in atTop, δ * r ≤ blockSum c r) : Blocks c := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hs.and (eventually_gt_atTop (0:ℕ)))
  obtain ⟨m,hm⟩ := exists_nat_gt (1/(δ/16))
  have hp : (0:ℝ) < δ/16 := by positivity
  have hm' : (0:ℝ) < m := (div_pos (by norm_num : (0:ℝ) < 1) hp).trans hm
  have hm₀ : 0 < m := Nat.cast_pos.mp hm'
  have he : (1:ℝ)/m < δ/16 := by
    apply (div_lt_iff₀ hm').mpr
    rw [mul_comm (δ/16)]
    exact (div_lt_iff₀ hp).mp hm
  refine ⟨m + 2^N, hm₀.trans_le (Nat.le_add_right m (2^N)), ?_⟩
  intro r
  apply (checkBlock_iff _ _ _).mpr
  by_cases hr : N ≤ r
  · obtain ⟨h,hpos⟩ := hN r hr
    obtain ⟨j,hj,hu,hf⟩ := block_index hpos hd h
    have hc : 2^j ≤ m * c (2^j) (32*r) := by
      apply (scale_iff hm₀ (pow_pos (by decide : 0 < (2:ℕ)) j) _).mpr
      rw [Nat.cast_pow, Nat.cast_ofNat]
      exact he.le.trans hf
    exact ⟨j,hj,hu,hc.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))⟩
  · have hl : 2^r ≤ m + 2^N :=
      (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : r ≤ N)).trans
        (Nat.le_add_left _ _)
    have hpos : 1 ≤ c (2^r) (32*r) := h1 r
    refine ⟨r,le_rfl,by omega,hl.trans ?_⟩
    simpa only [mul_one] using Nat.mul_le_mul_left (m + 2^N) hpos

theorem checkBlock_mono {c : Counter} {m M r : ℕ} (hm : m ≤ M)
    (h : checkBlock c m r = true) : checkBlock c M r = true := by
  obtain ⟨j,hj,hk,hs⟩ := (checkBlock_iff c m r).mp h
  exact (checkBlock_iff c M r).mpr ⟨j,hj,hk,hs.trans (Nat.mul_le_mul_right _ hm)⟩

theorem fast_of_blocks {c : Counter} (mono : ∀ X : ℕ, ∀ {T U : ℕ}, T ≤ U → c X T ≤ c X U)
    (h : Blocks c) : Fast c := by
  obtain ⟨m,hm,hc⟩ := h
  refine ⟨m,hm,?_⟩
  intro d
  obtain ⟨j,hj,_,hs⟩ := (checkBlock_iff c m d).mp (hc d)
  exact ⟨j,hj,hs.trans (Nat.mul_le_mul_left m (mono _ (Nat.mul_le_mul_left 32 hj)))⟩

theorem many_of_fast {c : Counter} (h : Fast c) : Many c := by
  obtain ⟨m,hm,hc⟩ := h
  refine ⟨m,hm,?_⟩
  intro d
  obtain ⟨j,hj,hs⟩ := hc d
  exact ⟨j,32*j,hj,hs⟩

/-- A fixed multiplier gives the quantitative conclusion δ ≥ 1/m. -/
theorem density_of_blocks {c : Counter} {f : ℕ → ℝ} {δ : ℝ}
    (hc : Represents c f) (hf : Tendsto f atTop (𝓝 δ))
    {m : ℕ} (hm : 0 < m) (h : ∀ r : ℕ, checkBlock c m r = true) :
    (1:ℝ)/m ≤ δ := by
  by_contra! hlt
  have hd : Tendsto (fun j : ℕ => f (2^j)) atTop (𝓝 δ) := hf.comp dyadic_cofinal
  obtain ⟨r,hr⟩ := eventually_atTop.1 (hd.eventually (gt_mem_nhds hlt))
  obtain ⟨j,hj,_,hs⟩ := (checkBlock_iff _ _ _).mp (h r)
  have he := (scale_iff hm (pow_pos (by decide : 0 < (2:ℕ)) j) _).mp hs
  exact (not_lt_of_ge (he.trans (hc.1 (2^j) (32*r)))) (hr j hj)

end CollatzDeltaOne.ShortCut.Prefix
