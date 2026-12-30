import CollatzDeltaOne.Positive.EnergyVariance
import CollatzDeltaOne.Positive.EnergyCount
import CollatzDeltaOne.Positive.LadderScale

/-! Weighted carry graphs. Adapted from CarryOrder, CarryRun, Carry and
CarryAtom. We distinguish counts using a shorter window and restrict graphs
by their sum of absolute carries. -/
noncomputable section
namespace CollatzDeltaOne.Positive.Sharp.Energy
open Finset CollatzUniformPrefixBound CollatzUniformPrefixBound.Carry
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

def fuel (m : ℕ → ℤ) (g : ℕ) := ∑ i ∈ range g, (m i).natAbs

def span (r : ℕ) : ℕ := Nat.log 2 r / 4 + 20

def Budget (D star : ℤ) (c : ℕ → ℕ) (g K p : ℕ) : Prop :=
  ∃ b m : ℕ → ℤ, Chain D c b m g ∧ b 0 = star*3^p ∧
    Centered D b g ∧ fuel m g ≤ K

theorem nz_le (m : ℕ → ℤ) (n : ℕ) : (nz m n).card ≤ fuel m n := by
  calc
    _ = ∑ _i ∈ nz m n, 1 := by simp
    _ ≤ ∑ i ∈ nz m n, (m i).natAbs := by
      refine sum_le_sum ?_
      intro i hi
      have hh := (mem_filter.mp hi).2
      omega
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)

theorem fuel_window {m : ℕ → ℤ} {n u g : ℕ} (h : u+g ≤ n) :
    fuel (fun i => m (u+i)) g ≤ fuel m n := by
  have hsub : (range g).image (fun i => u+i) ⊆ range n := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp hi
    exact mem_range.mpr (by omega)
  have he : Set.InjOn (fun i => u+i) (↑(range g) : Set ℕ) :=
    fun _ _ _ _ h' => Nat.add_left_cancel h'
  have hh := sum_le_sum_of_subset_of_nonneg (f := fun i => (m i).natAbs) hsub
    (fun _ _ _ => Nat.zero_le _)
  rw [sum_image he] at hh
  exact hh

private theorem span_period (r : ℕ) : 2 ≤ span r ∧ 2*width r < (2:ℕ)^(2*span r-3) := by
  refine ⟨by unfold span; omega, ?_⟩
  rw [width, ← pow_succ']
  exact Nat.pow_lt_pow_right (by decide) (by unfold span; omega)

private theorem span_unique_le {g r p q : ℕ} {b : ℤ} (hg : g = span r)
    (hb : ¬ (4:ℤ) ∣ b) (hp : p-q ≤ 2*width r) (hle : q ≤ p)
    (h : (4:ℤ)^g ∣ b*3^p - b*3^q) : p = q := by
  have he : b*3^p - b*3^q = 3^q * (b*(3^(p-q)-1)) := by
    have heq : (3:ℤ)^p = 3^q * 3^(p-q) := by rw [← pow_add, Nat.add_sub_of_le hle]
    rw [heq]
    ring
  have aux := span_period r
  rw [← hg] at aux
  obtain ⟨hg', hper⟩ := aux
  rw [he, four_eq] at h
  have ht := cancel_odd (odd_three q) h
  rw [show 2*g = (2*g-1)+1 by omega] at ht
  have ht' := cancel_star hb ht
  have horder := order_two (2*g-4) (p-q)
  rw [show 2*g-4+3 = 2*g-1 by omega, show 2*g-4+1 = 2*g-3 by omega] at horder
  have hdiv := horder.mp ht'
  by_contra hne
  have := Nat.le_of_dvd (by omega : 0 < p-q) hdiv
  omega

theorem span_unique {l g r p q : ℕ} {b : ℤ} (hg : g = span r)
    (hb : ¬ (4:ℤ) ∣ b) (hp : Inside r l p) (hq : Inside r l q)
    (h : (4:ℤ)^g ∣ b*3^p - b*3^q) : p = q := by
  unfold Inside at hp hq
  rcases le_total q p with hle | hle
  · exact span_unique_le hg hb (by omega) hle h
  · exact (span_unique_le hg hb (by omega) hle (by
      rw [← neg_sub]
      exact dvd_neg.mpr h)).symm

theorem one_count {D star : ℤ} {c : ℕ → ℕ} {b m b' m' : ℕ → ℤ}
    {l g r p q : ℕ} (hg : g = span r) (hb : ¬ (4:ℤ) ∣ star)
    (hp : Inside r l p) (hq : Inside r l q)
    (h : Chain D c b m g) (h' : Chain D c b' m' g)
    (hx : b 0 = star*3^p) (hx' : b' 0 = star*3^q)
    (he : ∀ i < g, m i = m' i) : p = q := by
  apply span_unique hg hb hp hq
  rw [← hx, ← hx']
  exact start_congruence h h' he

private theorem graph_budget {m : ℕ → ℤ} {g K : ℕ} (hm : ∀ i < g, |m i| ≤ 6)
    (hk : fuel m g ≤ K) :
    graph m g ⊆ alphabet g ∧ (∀ p ∈ graph m g, p.2 ≠ 0) ∧
      (∑ p ∈ graph m g, p.2.natAbs) ≤ K := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    have hu := (mem_filter.mp hi).1
    exact mem_product.mpr ⟨hu,mem_Icc.mpr (abs_le.mp (hm i (mem_range.mp hu)))⟩
  · intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact (mem_filter.mp hi).2
  · have hin : Set.InjOn (fun i => (i,m i)) (↑(nz m g) : Set ℕ) :=
      fun _ _ _ _ he => congrArg Prod.fst he
    rw [graph, sum_image hin]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans hk

theorem weighted_count {D star : ℤ} {c : ℕ → ℕ} {g r K l : ℕ}
    (hg : g = span r) (hb : ¬ (4:ℤ) ∣ star)
    (hD : 0 < D) (hc : ∀ j < g, c j ≤ 2)
    (S : Finset ℕ) (hS : ∀ p ∈ S, Inside r l p ∧ Budget D star c g K p) :
    (S.card:ℝ) ≤ (16:ℝ)^K * (8/7:ℝ)^g := by
  let U := (alphabet g).powerset.filter fun A => (∀ p ∈ A, p.2 ≠ 0) ∧
    (∑ p ∈ A, p.2.natAbs) ≤ K
  let F := fun A => S.filter (Fits D star c g A)
  have hsub : S ⊆ U.biUnion F := by
    intro p hp
    obtain ⟨_,b,m,h,h0,hb',hk⟩ := hS p hp
    obtain ⟨hsub',hrest⟩ := graph_budget (carry_bound hD hc h hb') hk
    exact mem_biUnion.mpr ⟨graph m g,mem_filter.mpr ⟨mem_powerset.mpr hsub',hrest⟩,
      mem_filter.mpr ⟨hp,b,m,h,h0,rfl⟩⟩
  have hcard (A : Finset (ℕ × ℤ)) : (F A).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp',b,m,h,h0,he⟩ := mem_filter.mp hp
    obtain ⟨hq',b',m',h',h0',he'⟩ := mem_filter.mp hq
    exact one_count hg hb (hS p hp').1 (hS q hq').1 h h' h0 h0'
      (graph_eq (he.trans he'.symm))
  have hb' : (U.card:ℝ) ≤ (16:ℝ)^K * (8/7:ℝ)^g := by
    refine graph_count g K U ?_
    intro A hA
    obtain ⟨ha,hb'⟩ := mem_filter.mp hA
    exact ⟨mem_powerset.mp ha,hb'⟩
  refine le_trans (Nat.cast_le.mpr ?_) hb'
  calc
    S.card ≤ ∑ A ∈ U, (F A).card := (card_le_card hsub).trans (by apply card_biUnion_le)
    _ ≤ ∑ _A ∈ U, 1 := sum_le_sum (fun A _ => hcard A)
    _ = U.card := by simp


theorem near_paths {D star : ℤ} {c : ℕ → ℕ} {g r K l : ℕ}
    (hg : g = span r) (hb : ¬ (4:ℤ) ∣ star)
    (hD : 0 < D) (hc : ∀ j < g, c j ≤ 2) (S : Finset (Word (2*l)))
    (hS : ∀ w ∈ S, Inside r l (wt w) ∧ Budget D star c g K (wt w)) :
    (S.card : ℝ) ≤ (16:ℝ)^K * (8/7:ℝ)^g * ((4:ℝ)^l / Real.sqrt ((l:ℝ)+1)) := by
  let T := S.image (fun w => wt w)
  have ht : (T.card:ℝ) ≤ (16:ℝ)^K * (8/7:ℝ)^g := by
    apply weighted_count (l := l) (D := D) (c := c) hg hb hD hc
    intro p hp
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hp
    exact hS w hw
  have hs : S ⊆ T.biUnion (CollatzUniformPrefixBound.slice (2*l)) := by
    intro w hw
    exact mem_biUnion.mpr ⟨wt w,mem_image_of_mem _ hw,(mem_slice w).mpr rfl⟩
  have hsum : S.card ≤ ∑ j ∈ T, (CollatzUniformPrefixBound.slice (2*l) j).card :=
    (card_le_card hs).trans (by apply card_biUnion_le)
  calc
    _ ≤ ∑ j ∈ T, ((CollatzUniformPrefixBound.slice (2*l) j).card : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _j ∈ T, (4:ℝ)^l / Real.sqrt ((l:ℝ)+1) :=
      sum_le_sum (fun j _ => slice_atom l j)
    _ = (T.card : ℝ) * ((4:ℝ)^l / Real.sqrt ((l:ℝ)+1)) := by
      rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)

theorem weighted_paths {D star : ℤ} {c : ℕ → ℕ} {g r K l : ℕ}
    (hg : g = span r) (hb : ¬ (4:ℤ) ∣ star)
    (hD : 0 < D) (hc : ∀ j < g, c j ≤ 2) (hl : l ≤ r)
    (S : Finset (Word (2*l))) (hS : ∀ w ∈ S, Budget D star c g K (wt w)) :
    (S.card : ℝ) ≤ (16:ℝ)^K * (8/7:ℝ)^g * ((4:ℝ)^l / Real.sqrt ((l:ℝ)+1)) +
      (1/2^60)*(4:ℝ)^l := by
  let F := fun w : Word (2*l) => Inside r l (wt w)
  have he : (S.card:ℝ) = ((S.filter F).card:ℝ) + (S.filter fun w => ¬ F w).card := by
    exact_mod_cast (card_filter_add_card_filter_not (s := S) F).symm
  rw [he]
  refine add_le_add (near_paths (c := c) hg hb hD hc _ ?_) (far_bound hl _ ?_)
  · intro w hw
    exact ⟨(mem_filter.mp hw).2, hS w (mem_filter.mp hw).1⟩
  · intro w hw
    exact (mem_filter.mp hw).2

#print axioms weighted_paths

end CollatzDeltaOne.Positive.Sharp.Energy
end
