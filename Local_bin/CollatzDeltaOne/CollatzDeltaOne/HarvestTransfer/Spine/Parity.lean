import CollatzDeltaOne.HarvestTransfer.Spine.Constants

/-!
Exact parity partition and the progression 3i+2.
No interval estimate or large integer comparison is used.
-/
namespace CollatzDeltaOne.HarvestTransfer
noncomputable section
open Finset Filter Topology
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 100000

def odds (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun x => Odd x ∧ reachesOne x)

def band (n : ℕ) : Finset ℕ :=
  (range n).filter (fun x => n < 3*x ∧ Odd x ∧ reachesOne x)

/-- The zero-step hit at one also survives a step, via 4 and 2. -/
private theorem hit_step (x : ℕ) : reachesOne (step x) ↔ reachesOne x := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k+1, by rw [Function.iterate_succ_apply, hk]⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      change x = 1 at hk
      subst x
      exact ⟨2, rfl⟩
    | succ k =>
      rw [Function.iterate_succ_apply] at hk
      exact ⟨k, hk⟩

private theorem hit_double (x : ℕ) : reachesOne (2*x) ↔ reachesOne x := by
  have hs : step (2*x) = x := by unfold step; split <;> omega
  have h := hit_step (2*x)
  rw [hs] at h
  exact h.symm

theorem all_split (n : ℕ) :
    (odds n).card + count (n/2) = count n := by
  let s := (Icc 1 (n/2)).filter reachesOne
  let f : ℕ → ℕ := fun x => 2*x
  have hi : Function.Injective f := by
    intro x y he
    change 2*x = 2*y at he
    omega
  have hc : (s.image f).card = count (n/2) := card_image_of_injective s hi
  have hd : Disjoint (odds n) (s.image f) := by
    refine Finset.disjoint_left.mpr ?_
    intro x h g
    obtain ⟨y, _, rfl⟩ := mem_image.mp g
    unfold odds at h
    obtain ⟨k, hk⟩ := (mem_filter.mp h).2.1
    change 2*y = 2*k+1 at hk
    omega
  have heq : odds n ∪ s.image f = (Icc 1 n).filter reachesOne := by
    unfold odds
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with h|h
      · obtain ⟨hi', _, hh⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hi', hh⟩
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        obtain ⟨hy', hr⟩ := mem_filter.mp hy
        obtain ⟨hl,hu⟩ := mem_Icc.mp hy'
        change 2*y ∈ (Icc 1 n).filter reachesOne
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (hit_double y).mpr hr⟩
    · intro hx
      obtain ⟨hi', hr⟩ := mem_filter.mp hx
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi'
      apply mem_union.mpr
      by_cases he : x % 2 = 0
      · right
        have hx2 : 2*(x/2) = x := by omega
        have hr' : reachesOne (2*(x/2)) := by rwa [hx2]
        refine mem_image.mpr ⟨x/2, ?_, hx2⟩
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (hit_double _).mp hr'⟩
      · left
        exact mem_filter.mpr ⟨hi', ⟨x/2, by omega⟩, hr⟩
  have hcard := congrArg Finset.card heq
  rw [card_union_of_disjoint hd, hc] at hcard
  exact hcard

private theorem hit_odd (j : ℕ) : reachesOne (2*j+1) ↔ reachesOne (3*j+2) := by
  have hs : step (2*j+1) = 2*(3*j+2) := by unfold step; split <;> omega
  rw [← hit_step (2*j+1), hs, hit_double]

theorem ap32_odds (n : ℕ) : apCount 3 2 n = (odds (2*n)).card := by
  let s := (range n).filter (fun j => reachesOne (3*j+2))
  let f : ℕ → ℕ := fun j => 2*j+1
  have hi : Function.Injective f := by
    intro i j h
    change 2*i+1 = 2*j+1 at h
    omega
  have heq : s.image f = odds (2*n) := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨hj',hr⟩ := mem_filter.mp hj
      have hu := mem_range.mp hj'
      change 2*j+1 ∈ odds (2*n)
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j,rfl⟩, (hit_odd j).mpr hr⟩
    · intro hx
      unfold odds at hx
      obtain ⟨hi', ⟨j, hj⟩, hr⟩ := mem_filter.mp hx
      change x = 2*j+1 at hj
      subst x
      have hu := (mem_Icc.mp hi').2
      exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_range.mpr (by omega), (hit_odd j).mp hr⟩, rfl⟩
  have hcard := congrArg Finset.card heq
  rw [card_image_of_injective s hi] at hcard
  exact hcard

theorem ap32_count (n : ℕ) : apCount 3 2 n + count n = count (2*n) := by
  rw [ap32_odds]
  simpa only [show 2*n/2 = n by omega] using all_split (2*n)


end
end CollatzDeltaOne.HarvestTransfer
