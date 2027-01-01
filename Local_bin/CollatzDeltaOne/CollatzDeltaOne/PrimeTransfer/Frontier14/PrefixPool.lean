import CollatzDeltaOne.PrimeTransfer.Frontier14.PrefixDepth
import CollatzDeltaOne.PrimeTransfer.Frontier14.PrefixMax

noncomputable section
namespace CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
open Filter Topology Finset
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

open CollatzAP

/-- Candidate indices can overlap or repeat. Only the finite filter
and the optimizer are allowed to determine what is actually charged. -/
structure Pool where
  ids : ℕ → Finset ℕ
  stop : ℕ → ℕ → ℕ
  depth : ℕ → ℕ → ℕ

namespace Pool
variable (c : Pool)

def word (y i : ℕ) := invWord (c.stop y i) (c.depth y i)

def eligible (E : Finset ℕ) (u y : ℕ) : Finset ℕ :=
  (c.ids y).filter fun i =>
    0 < c.stop y i ∧ ¬ 3 ∣ c.stop y i ∧ c.stop y i % 3^2091 ∉ E ∧
    orbit (c.depth y i) (c.stop y i) = y ∧ Within u (c.word y i)

def best (E : Finset ℕ) (u y : ℕ) : ℝ := optimum (c.eligible E u y) (c.word y)

/-- Screen length before constructing parity words. The precise
window depends only on the count of odd steps. -/
def screened (E : Finset ℕ) (u y : ℕ) : Finset ℕ :=
  (c.ids y).filter fun i =>
    32295 ≤ c.depth y i ∧ c.depth y i ≤ 43255+u ∧
    0 < c.stop y i ∧ ¬ 3 ∣ c.stop y i ∧ c.stop y i % 3^2091 ∉ E ∧
    orbit (c.depth y i) (c.stop y i) = y ∧
    marks (c.word y i) ≤ 6881 ∧ c.depth y i ∈ depths u (marks (c.word y i))

theorem screened_eq (E : Finset ℕ) (u y : ℕ) :
    c.screened E u y = c.eligible E u y := by
  ext i
  rw [screened,eligible,mem_filter,mem_filter]
  have hl : (c.word y i).length = c.depth y i := invWord_length _ _
  have he := within_depths u (c.word y i)
  rw [hl] at he
  constructor
  · rintro ⟨hi,_,_,hp,hu,ho,hr,hw⟩
    exact ⟨hi,hp,hu,ho,hr,he.mpr hw⟩
  · rintro ⟨hi,hp,hu,ho,hr,hw⟩
    have hc := coarse hw
    rw [hl] at hc
    exact ⟨hi,hc.1,hc.2,hp,hu,ho,hr,he.mp hw⟩

theorem best_screened (E : Finset ℕ) (u y : ℕ) :
    c.best E u y = optimum (c.screened E u y) (c.word y) := by
  rw [screened_eq, best]

/-- Every feasible family from the pool gives a certified lower bound
on the selected value, without exhibiting which leaves are selected. -/
theorem lower {E : Finset ℕ} {u y : ℕ} {s : Finset ℕ}
    (hs : s ⊆ c.eligible E u y) (hf : Free s (c.word y)) :
    (∑ i ∈ s, weight (c.word y i)) ≤ c.best E u y :=
  dominates _ _ (fun i _ => invWord_binary _ _) hs hf

theorem fewer_exclusions {E F : Finset ℕ} (h : E ⊆ F) (u y : ℕ) :
    c.best F u y ≤ c.best E u y := by
  obtain ⟨s,hs,hf,he⟩ := attain (c.eligible F u y) (c.word y) (fun i _ => invWord_binary _ _)
  refine he.ge.trans (c.lower ?_ hf)
  intro i hi
  obtain ⟨h0,hp,hu,hout,hx,hb⟩ := mem_filter.mp (hs hi)
  exact mem_filter.mpr ⟨h0,hp,hu,fun e => hout (h e),hx,hb⟩

/-- Simultaneous attainment at all sources. The resulting book retains
the pointwise mark and height limits, even when some families are empty. -/
theorem select (S E : Finset ℕ) (u : ℕ) :
    ∃ b : Book S, b.Safe E ∧ b.mass = c.best E u ∧
      ∀ y ∈ S, ∀ i ∈ b.codes y, Limits u (b.code y i) := by
  classical
  have h (y : ℕ) := attain (c.eligible E u y) (c.word y) (fun i _ => invWord_binary _ _)
  choose s hs hf hv using h
  let b : Book S := {
    codes := s
    stop := c.stop
    depth := c.depth
    lands := fun y _ i hi => (mem_filter.mp (hs y hi)).2.2.2.2.1
    free := fun y _ => hf y }
  refine ⟨b,?_,?_,?_⟩
  · intro y _ i hi
    obtain ⟨_,hp,hu,ho,_⟩ := mem_filter.mp (hs y hi)
    exact ⟨hp,hu,ho⟩
  · exact funext hv
  · intro y _ i hi
    exact (limits_iff _ _).mpr (mem_filter.mp (hs y hi)).2.2.2.2.2

end Pool

end CollatzDeltaOne.PrimeTransfer.Frontier14.Prefix
end
