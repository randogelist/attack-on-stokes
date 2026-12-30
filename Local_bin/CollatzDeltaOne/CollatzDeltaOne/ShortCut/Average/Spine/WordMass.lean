import CollatzDeltaOne.ShortCut.Average.Spine.Early
import CollatzDeltaOne.ShortCut.Average.Spine.TestInvariant
import CollatzDeltaOne.ShortCut.Average.Spine.ParityRepresentative
import CollatzDeltaOne.ShortCut.Average.Spine.Realize

/-! Exact mass formula at the last rank covered by the representatives. -/
namespace CollatzDeltaOne.ShortCut.Average
open Finset CollatzAP CollatzUniformPrefixBound
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def testedHits (r h : ℕ → ℕ) (j k t : ℕ) : Finset (Word t) :=
  (hitWords t k).filter (fun w => ∃ a ∈ range (2^t),
    parityWord t a = w ∧ tests r h j t a)

theorem Representatives.pool_image {Y : Finset ℕ} {s k : ℕ}
    (H : Representatives Y k) (hs : Y ⊆ Inverse.layer s)
    (r h : ℕ → ℕ) (j t : ℕ) (ht : 0 < t) :
    (pool s Y r h j k t).image (parityWord t) = testedHits r h j k t := by
  ext w
  constructor
  · intro hw
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
    obtain ⟨_,_,ho,hodd,hpass⟩ := mem_pool.mp hn
    obtain ⟨a,ha,he⟩ := parity_representative t n
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,word_data ho hodd ht⟩,
      a,ha,he,(tests_invariant r h j he).mpr hpass⟩
  · intro hw
    obtain ⟨hm,a,_ha,haw,htest⟩ := mem_filter.mp hw
    obtain ⟨_,hwk,i,hi,hbit⟩ := mem_filter.mp hm
    obtain ⟨y,hy,hc⟩ := H.choose_offset t (offset w)
    have hcw : 2^t * y ≡ offset w [MOD 3^wt w] := by rw [hwk]; exact hc
    obtain ⟨n,hny,hnw⟩ := realize_word w (Inverse.layer_positive (hs hy)) hcw
    have hl : n ∈ Inverse.layer (s+t) := by
      rw [Inverse.mem_layer_iff, orbit_add, hny]
      exact (Inverse.mem_layer_iff s y).mp (hs hy)
    have ho : Inverse.odds t n = k := by
      rw [eq_record, ← parityWord_wt, hnw, hwk]
    have hodd : n % 2 = 1 := by
      rw [← hnw] at hbit
      unfold parityWord at hbit
      rw [hi] at hbit
      change decide (n % 2 ≠ 0) = true at hbit
      have hnz := of_decide_eq_true hbit
      omega
    refine mem_image.mpr ⟨n, mem_pool.mpr ⟨hl, ?_,ho,hodd,?_⟩,hnw⟩
    · rw [hny]; exact hy
    · exact (tests_invariant r h j (haw.trans hnw.symm)).mp htest

theorem Representatives.pool_card {Y : Finset ℕ} {s k : ℕ}
    (H : Representatives Y k) (hs : Y ⊆ Inverse.layer s)
    (r h : ℕ → ℕ) (j t : ℕ) (ht : 0 < t) :
    (pool s Y r h j k t).card = (testedHits r h j k t).card := by
  have hinj : Set.InjOn (parityWord t) ↑(pool s Y r h j k t) := by
    intro a ha b hb he
    obtain ⟨_,hya,hoa,_,_⟩ := mem_pool.mp ha
    obtain ⟨_,hyb,_,_,_⟩ := mem_pool.mp hb
    exact same_word_node (H.unique _ hya _ hyb (word_congruence hoa he)) he
  rw [← H.pool_image hs r h j t ht, card_image_of_injOn hinj]

theorem Representatives.mean_tested {Y : Finset ℕ} {s k : ℕ}
    (H : Representatives Y k) (hs : Y ⊆ Inverse.layer s) (hk : 0 < k)
    (r h : ℕ → ℕ) (j m : ℕ) :
    meanThrough s Y r h j k m =
      ∑ t ∈ Ico k m, ((testedHits r h j k t).card : ℝ) / (2:ℝ)^t := by
  rw [H.mean_eq]
  refine sum_congr rfl fun t ht => ?_
  rw [H.pool_card hs r h j t (hk.trans_le (mem_Ico.mp ht).1)]
  field_simp <;> ring

end
end CollatzDeltaOne.ShortCut.Average
