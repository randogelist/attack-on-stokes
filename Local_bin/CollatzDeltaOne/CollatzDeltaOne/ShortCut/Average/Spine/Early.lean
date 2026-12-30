import CollatzDeltaOne.ShortCut.Average.Spine.FirstHit
import CollatzDeltaOne.ShortCut.Average.Spine.Representatives
import CollatzDeltaOne.ShortCut.Average.Spine.WordCode
import CollatzDeltaOne.ShortCut.Average.Spine.Stopped

/-! A bound for the actual stopped averages at all positive ranks
up to the depth of a complete residue system. -/
namespace CollatzDeltaOne.ShortCut.Average
open Finset CollatzAP CollatzUniformPrefixBound
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def acceptedAt (s : ℕ) (r h : ℕ → ℕ) (j k t y : ℕ) : Finset ℕ :=
  (starts s t k y).filter (fun n => n%2 = 1 ∧ tests r h j t n)

def pool (s : ℕ) (Y : Finset ℕ) (r h : ℕ → ℕ) (j k t : ℕ) : Finset ℕ :=
  Y.biUnion (acceptedAt s r h j k t)

theorem mem_pool {s : ℕ} {Y : Finset ℕ} {r h : ℕ → ℕ} {j k t n : ℕ} :
    n ∈ pool s Y r h j k t ↔
      n ∈ Inverse.layer (s+t) ∧ orbit t n ∈ Y ∧ Inverse.odds t n = k ∧
        n%2 = 1 ∧ tests r h j t n := by
  simp only [pool, mem_biUnion, acceptedAt, starts, mem_filter]
  constructor
  · rintro ⟨y,hy,⟨hl,he,hk⟩,ho,hp⟩
    exact ⟨hl,he.symm ▸ hy,hk,ho,hp⟩
  · rintro ⟨hl,hy,hk,ho,hp⟩
    exact ⟨orbit t n,hy,⟨hl,rfl,hk⟩,ho,hp⟩

theorem pool_mass (s : ℕ) (Y : Finset ℕ) (r h : ℕ → ℕ) (j k t : ℕ) :
    (∑ y ∈ Y, stoppedPart s r h j k t y) =
      ((pool s Y r h j k t).card : ℝ) * ((3:ℝ)^k / 2^t) := by
  have hd : Set.PairwiseDisjoint (↑Y : Set ℕ) (acceptedAt s r h j k t) := by
    intro x _ y _ hxy
    apply disjoint_left.mpr
    intro n hx hy
    unfold acceptedAt at hx hy
    have hu := (mem_starts (mem_filter.mp hx).1).1
    have hv := (mem_starts (mem_filter.mp hy).1).1
    exact hxy (hu.symm.trans hv)
  calc
    _ = ∑ n ∈ pool s Y r h j k t, Inverse.factor t n := by
      unfold pool
      rw [sum_biUnion hd] <;> rfl
    _ = ∑ _n ∈ pool s Y r h j k t, (3:ℝ)^k / 2^t := by
      refine sum_congr rfl fun n hn => ?_
      rw [Inverse.factor,(mem_pool.mp hn).2.2.1]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- At fixed word the lower k ternary digits of the cut site are
forced. The remaining digits distinguish at most 3^(q-k) choices. -/
theorem pool_count {Y : Finset ℕ} {q : ℕ} (H : Representatives Y q)
    (s : ℕ) (r h : ℕ → ℕ) (j k t : ℕ) (hk : k ≤ q) (ht : 0 < t) :
    (pool s Y r h j k t).card ≤ (hitWords t k).card * 3^(q-k) := by
  let code := fun n : ℕ => (parityWord t n, (orbit t n % 3^q) / (3^k))
  have hc : (pool s Y r h j k t).card ≤
      ((hitWords t k) ×ˢ range (3^(q-k))).card := by
    apply card_le_card_of_injOn code
    · intro n hn
      obtain ⟨_,_,ho,hodd,_⟩ := mem_pool.mp hn
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,word_data ho hodd ht⟩,
        mem_range.mpr (extension_lt q k (orbit t n) hk)⟩
    · intro a ha b hb he
      obtain ⟨_,hya,hoa,_,_⟩ := mem_pool.mp ha
      obtain ⟨_,hyb,_,_,_⟩ := mem_pool.mp hb
      have hw : parityWord t a = parityWord t b := congrArg Prod.fst he
      have hh : (orbit t a % 3^q) / (3^k) = (orbit t b % 3^q) / (3^k) :=
        congrArg Prod.snd he
      exact same_word_node (H.extension hk hya hyb (word_congruence hoa hw) hh) hw
  rwa [card_product, card_range] at hc

theorem Representatives.mean_eq {Y : Finset ℕ} {q : ℕ} (H : Representatives Y q)
    (s : ℕ) (r h : ℕ → ℕ) (j k m : ℕ) :
    meanThrough s Y r h j k m =
      ∑ t ∈ Ico k m, ((pool s Y r h j k t).card : ℝ) * ((3:ℝ)^k / 2^t) / (3:ℝ)^q := by
  unfold meanThrough
  rw [sum_comm, H.size, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_div]
  refine sum_congr rfl fun t _ => ?_
  rw [pool_mass]

theorem Representatives.mean_le_one {Y : Finset ℕ} {q : ℕ} (H : Representatives Y q)
    (s : ℕ) (r h : ℕ → ℕ) (j k m : ℕ) (hk : 0 < k) (hkq : k ≤ q) :
    meanThrough s Y r h j k m ≤ 1 := by
  rw [H.mean_eq]
  refine le_trans ?_ (hitWords_budget k m)
  refine sum_le_sum fun t ht => ?_
  have hc : ((pool s Y r h j k t).card : ℝ) ≤
      (hitWords t k).card * (3:ℝ)^(q-k) := by
    exact_mod_cast pool_count H s r h j k t hkq (hk.trans_le (mem_Ico.mp ht).1)
  have hp : (3:ℝ)^q = 3^(q-k)*3^k := by rw [← pow_add, Nat.sub_add_cancel hkq]
  calc
    _ ≤ ((hitWords t k).card * (3:ℝ)^(q-k)) * ((3:ℝ)^k / 2^t) / (3:ℝ)^q :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
        (by positivity)
    _ = _ := by rw [hp]; field_simp <;> ring

theorem Representatives.stopped_bounds {Y : Finset ℕ} {q : ℕ} (H : Representatives Y q)
    (s : ℕ) (r h : ℕ → ℕ) (j k : ℕ) (hk : 0 < k) (hkq : k ≤ q) :
    (∀ m, meanThrough s Y r h j k m ≤ stopped s Y r h j k) ∧
      stopped s Y r h j k ≤ 1 := by
  have hu : ∀ z ∈ Set.range (meanThrough s Y r h j k), z ≤ 1 := by
    rintro z ⟨m,rfl⟩
    exact H.mean_le_one s r h j k m hk hkq
  unfold stopped
  exact ⟨fun m => le_csSup ⟨1,hu⟩ ⟨m,rfl⟩, csSup_le (Set.range_nonempty _) hu⟩

end
end CollatzDeltaOne.ShortCut.Average
