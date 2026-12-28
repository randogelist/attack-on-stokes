import RoyalCourtWOB.PrimeReal.Spine.Bands
import RoyalCourtWOB.PrimeReal.Spine.Enumeration
import RoyalCourtWOB.PrimeReal.Spine.Joint

/-! Select disjoint blocks and derive the placement data from counts. -/
namespace RoyalCourtWOB.PrimeReal
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem blockEnd_step (j : ℕ) : blockEnd (j+1) = 16 * blockEnd j := by
  unfold blockEnd
  rw [pow_succ]
  ring

theorem blockEnd_strict : StrictMono blockEnd := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hp : 0 < blockEnd i := by unfold blockEnd; positivity
  rw [blockEnd_step]
  omega

theorem blockEnd_init (k : ℕ) : 2^50 ≤ blockEnd k := by
  simpa only [blockEnd,pow_zero,mul_one] using blockEnd_strict.monotone (Nat.zero_le k)

theorem block_facts {r k : ℕ} (h : r ∈ rootBlock (blockEnd k)) :
    Root r ∧ blockEnd k < r ∧ r ≤ blockEnd (k+1) := by
  obtain ⟨hl,hr⟩ := Finset.mem_filter.mp h
  rw [blockEnd_step]
  exact ⟨hr,Finset.mem_Ioc.mp hl⟩

theorem block_index {r i j : ℕ} (hi : r ∈ rootBlock (blockEnd i))
    (hj : r ∈ rootBlock (blockEnd j)) : i = j := by
  obtain ⟨_,ha,hb⟩ := block_facts hi
  obtain ⟨_,hc,hd⟩ := block_facts hj
  rcases lt_trichotomy i j with h | h | h
  · exact (hc.not_ge (hb.trans (blockEnd_strict.monotone (show i+1 ≤ j from h)))).elim
  · exact h
  · exact (ha.not_ge (hd.trans (blockEnd_strict.monotone (show j+1 ≤ i from h)))).elim

structure Slices where
  chunk : ℕ → Finset ℕ
  tag : ℕ → ℕ
  extra : ℕ → ℕ
  spec : ∀ k, chunk k ⊆ rootBlock (blockEnd k) ∧ (chunk k).card = 2^17 ∧
    tag k ∈ rootBlock (blockEnd k) ∧ tag k ∉ chunk k ∧
    extra k ∈ rootBlock (blockEnd k) ∧ extra k ∉ chunk k ∧ tag k ≠ extra k

theorem PrimeEstimates.data (h : PrimeEstimates) : Nonempty Slices := by
  choose s u v hs using h.slices
  exact ⟨⟨s,u,v,hs⟩⟩

namespace Slices

variable (a : Slices)

def stock : Set ℕ := {r | (Root r ∧ r ≤ 2^50) ∨ ∃ k, r ∈ a.chunk k}
def unused : Set ℕ := {r | Root r ∧ r ∉ a.stock ∧ r ∉ Set.range a.tag}

theorem stock_root {r : ℕ} (hr : r ∈ a.stock) : Root r := by
  rcases hr with h | ⟨k,h⟩
  · exact h.1
  · exact (block_facts ((a.spec k).1 h)).1

theorem large {r k : ℕ} (hr : r ∈ rootBlock (blockEnd k)) : 2^50 < r :=
  lt_of_le_of_lt (blockEnd_init k) (block_facts hr).2.1

theorem stock_miss {r k : ℕ} (hr : r ∈ rootBlock (blockEnd k)) (hn : r ∉ a.chunk k) :
    r ∉ a.stock := by
  rintro (⟨_,hl⟩ | ⟨j,hj⟩)
  · exact (large hr).not_ge hl
  · have he := block_index ((a.spec j).1 hj) hr
    subst j
    exact hn hj

theorem tag_mem (k : ℕ) : a.tag k ∈ rootBlock (blockEnd k) := (a.spec k).2.2.1

theorem extra_mem (k : ℕ) : a.extra k ∈ rootBlock (blockEnd k) :=
  (a.spec k).2.2.2.2.1

theorem extra_unused (k : ℕ) : a.extra k ∈ a.unused := by
  have he := a.extra_mem k
  refine ⟨(block_facts he).1,a.stock_miss he (a.spec k).2.2.2.2.2.1,?_⟩
  rintro ⟨j,hj⟩
  have ht := a.tag_mem j
  rw [hj] at ht
  have h := block_index ht he
  subst j
  exact (a.spec k).2.2.2.2.2.2 hj

theorem stock_unbounded (n : ℕ) : ∃ r ∈ a.stock, n < r := by
  have hc : 0 < (a.chunk n).card := by rw [(a.spec n).2.1]; positivity
  obtain ⟨r,hr⟩ := Finset.card_pos.mp hc
  exact ⟨r,Or.inr ⟨n,hr⟩,lt_of_le_of_lt (blockEnd_strict.id_le n)
    (block_facts ((a.spec n).1 hr)).2.1⟩

theorem unused_unbounded (n : ℕ) : ∃ r ∈ a.unused, n < r :=
  ⟨a.extra n,a.extra_unused n,lt_of_le_of_lt (blockEnd_strict.id_le n)
    (block_facts (a.extra_mem n)).2.1⟩

theorem candidate_unbounded (n : ℕ) : ∃ r ∈ Set.range a.tag, n < r :=
  ⟨a.tag n,⟨n,rfl⟩,lt_of_le_of_lt (blockEnd_strict.id_le n)
    (block_facts (a.tag_mem n)).2.1⟩

theorem later (h : PrimeEstimates) {r : ℕ} (hr : r ∈ a.stock) :
    ∃ (K : ℕ) (s : Finset ℕ), 0 < K ∧ 2*K^2 ≤ s.card ∧
      ∀ q ∈ s, q ∈ a.stock ∧ r < q ∧ q ≤ K*r := by
  by_cases small : 16*r ≤ 2^50
  · have hc := h.small (a.stock_root hr).1.le
    refine ⟨16,rootBlock r,by decide,le_trans (by decide : 2*16^2 ≤ 7167) hc,?_⟩
    intro q hq
    obtain ⟨hw,hroot⟩ := Finset.mem_filter.mp hq
    obtain ⟨hl,hu⟩ := Finset.mem_Ioc.mp hw
    exact ⟨Or.inl ⟨hroot,hu.trans small⟩,hl,hu⟩
  have pos : ∃ k, r ≤ blockEnd k ∧ blockEnd k ≤ 16*r := by
    rcases hr with ⟨_,h0⟩ | ⟨k,hk⟩
    · have hinit : blockEnd 0 = 2^50 := by simp [blockEnd]
      exact ⟨0,by omega,by omega⟩
    · obtain ⟨_,hl,hu⟩ := block_facts ((a.spec k).1 hk)
      exact ⟨k+1,hu,by rw [blockEnd_step]; omega⟩
  obtain ⟨k,h₁,h₂⟩ := pos
  refine ⟨256,a.chunk k,by decide,by rw [(a.spec k).2.1] <;> decide,?_⟩
  intro q hq
  obtain ⟨_,hl,hu⟩ := block_facts ((a.spec k).1 hq)
  rw [blockEnd_step] at hu
  exact ⟨Or.inr ⟨k,hq⟩,lt_of_le_of_lt h₁ hl,by omega⟩

theorem positions (h : PrimeEstimates) :
    ∃ p : Positions, Set.range p.filler = a.stock ∧ Set.range p.free = a.unused ∧
      p.candidates = Set.range a.tag := by
  obtain ⟨e,he,hre⟩ := enumerate_set a.stock_unbounded
  obtain ⟨d,hd,hrd⟩ := enumerate_set a.unused_unbounded
  have fillMem (i : ℕ) : e i ∈ a.stock := by rw [← hre]; exact ⟨i,rfl⟩
  have freeMem (i : ℕ) : d i ∈ a.unused := by rw [← hrd]; exact ⟨i,rfl⟩
  have reserve : ReserveIndices e := by
    refine reserve_of_windows he (fun i => a.stock_root (fillMem i)) ?_ ?_
    · refine ⟨rootBlock (2^20),h.small le_rfl,?_⟩
      intro r hr
      obtain ⟨hi,hroot⟩ := Finset.mem_filter.mp hr
      have hu := (Finset.mem_Ioc.mp hi).2
      rw [hre]
      exact ⟨Or.inl ⟨hroot,by omega⟩,by omega⟩
    · intro n
      rw [hre]
      exact a.later h (fillMem n)
  let p : Positions := {
    filler := e
    free := d
    candidates := Set.range a.tag
    reserve := reserve
    increasing := hd
    roots := by
      intro i
      have hd' := freeMem i
      exact ⟨hd'.1,lt_of_not_ge (fun hl => hd'.2.1 (Or.inl ⟨hd'.1,hl⟩))⟩
    spare := by
      rintro _ ⟨k,rfl⟩
      exact ⟨(block_facts (a.tag_mem k)).1,large (a.tag_mem k)⟩
    unbounded := a.candidate_unbounded
    apart := fun i j heq => (freeMem i).2.1 (heq.symm ▸ fillMem j)
    free_out := fun i => (freeMem i).2.2
    filler_out := by
      rintro i ⟨k,hk⟩
      exact a.stock_miss (a.tag_mem k) (a.spec k).2.2.2.1 (hk.symm ▸ fillMem i)
  }
  exact ⟨p,hre,hrd,rfl⟩

theorem budget : blockBudget (a.stock ∪ Set.range a.tag) := by
  intro k
  let W := (Finset.Ioc (blockEnd k) (blockEnd (k+1))).filter
    (fun r => r ∈ a.stock ∪ Set.range a.tag)
  have sub : W ⊆ insert (a.tag k) (a.chunk k) := by
    intro r hr
    obtain ⟨hi,hm⟩ := Finset.mem_filter.mp hr
    have hu := Finset.mem_Ioc.mp hi
    have hx (hroot : Root r) : r ∈ rootBlock (blockEnd k) := by
      rw [blockEnd_step] at hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr hu,hroot⟩
    rcases hm with hs | ⟨j,rfl⟩
    · have hh := hx (a.stock_root hs)
      by_cases hc : r ∈ a.chunk k
      · exact Finset.mem_insert.mpr (Or.inr hc)
      · exact (a.stock_miss hh hc hs).elim
    · have he := block_index (a.tag_mem j) (hx (block_facts (a.tag_mem j)).1)
      subst j
      exact Finset.mem_insert_self _ _
  refine (Finset.card_le_card sub).trans ?_
  rw [Finset.card_insert_of_notMem (a.spec k).2.2.2.1,(a.spec k).2.1]

end Slices

theorem BX31_positions (h : PrimeEstimates) :
    ∃ a : Positions, blockBudget (Set.range a.filler ∪ a.candidates) ∧
      ∀ r, Root r → r ∉ Set.range a.free → r ∈ Set.range a.filler ∪ a.candidates := by
  obtain ⟨s⟩ := h.data
  obtain ⟨a,he,hd,hc⟩ := s.positions h
  refine ⟨a,?_,?_⟩
  · rw [he,hc]
    exact s.budget
  · rw [he,hc,hd]
    intro r hr hn
    by_cases hm : r ∈ s.stock
    · exact Or.inl hm
    · exact Or.inr (by by_contra ht; exact hn ⟨hr,hm,ht⟩)

end
end RoyalCourtWOB.PrimeReal
