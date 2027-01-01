import CollatzDeltaOne.CountRoutes.Spine.Definitions

/-! Split ordinary successes by parity without any interval estimate. -/
namespace CollatzDeltaOne.CountRoutes
noncomputable section
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000

def odds (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter (fun x => Odd x ∧ reachesOne x)

/-- Exact partition by parity. Every even success is the double of a success. -/
theorem parity_split (n : ℕ) : (odds n).card + count (n/2) = count n := by
  let s := (Icc 1 (n/2)).filter reachesOne
  let f : ℕ → ℕ := fun x => 2*x
  have hi : Function.Injective f := by
    intro x y he
    change 2*x = 2*y at he
    omega
  have hc : (s.image f).card = count (n/2) := card_image_of_injective s hi
  have hd : Disjoint (odds n) (s.image f) := by
    refine disjoint_left.mpr ?_
    intro x h g
    obtain ⟨y, _, rfl⟩ := mem_image.mp g
    obtain ⟨k, hk⟩ := (mem_filter.mp h).2.1
    change 2*y = 2*k+1 at hk
    omega
  have hu : odds n ∪ s.image f = (Icc 1 n).filter reachesOne := by
    ext x
    rw [mem_union]
    constructor
    · rintro (h|h)
      · obtain ⟨hx, _, hh⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨hx, hh⟩
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        obtain ⟨hy', hr⟩ := mem_filter.mp hy
        obtain ⟨hl,hh⟩ := mem_Icc.mp hy'
        change 2*y ∈ (Icc 1 n).filter reachesOne
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (reaches_double y).mpr hr⟩
    · intro hx
      obtain ⟨hb,hr⟩ := mem_filter.mp hx
      obtain ⟨hl,hh⟩ := mem_Icc.mp hb
      by_cases e : x % 2 = 0
      · right
        have h2 : 2*(x/2) = x := by omega
        have hm : reachesOne (x/2) := (reaches_double (x/2)).mp (by rwa [h2])
        exact mem_image.mpr ⟨x/2, mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, hm⟩, h2⟩
      · left
        exact mem_filter.mpr ⟨hb, ⟨x/2, by omega⟩, hr⟩
  calc
    (odds n).card + count (n/2) = (odds n).card + (s.image f).card := by rw [hc]
    _ = (odds n ∪ s.image f).card := (card_union_of_disjoint hd).symm
    _ = count n := congrArg Finset.card hu

end
end CollatzDeltaOne.CountRoutes
