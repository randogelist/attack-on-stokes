import CollatzUniformPrefixBound.Spine.CarryRun

/-! BXM.2 finite counting. A fixed history determines star.
The g counts after the predicted exit are held fixed in each fibre. -/

namespace CollatzUniformPrefixBound.Carry
open Finset
open scoped Classical
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- K slots, each empty or filled with one member of U,
can represent every subset of U of size at most K. Forget slot order. -/
def pool {α : Type} (U : Finset α) : ℕ → Finset (Finset α)
  | 0 => {∅}
  | K+1 => pool U K ∪ (U ×ˢ pool U K).image (fun p => insert p.1 p.2)

theorem mem_pool {α : Type} {S U : Finset α} {K : ℕ}
    (h : S ⊆ U) (hk : S.card ≤ K) : S ∈ pool U K := by
  induction K generalizing S with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    simp [he,pool]
  | succ K ih =>
    rw [pool]
    by_cases h0 : S.card ≤ K
    · exact mem_union.mpr (Or.inl (ih h h0))
    obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < S.card)
    have h1 := ih (S := S.erase x) (fun _ hz => h (mem_of_mem_erase hz))
      (by rw [card_erase_of_mem hx]; omega)
    exact mem_union.mpr (Or.inr (mem_image.mpr
      ⟨(x, S.erase x),mem_product.mpr ⟨h hx,h1⟩,insert_erase hx⟩))

theorem pool_card {α : Type} (U : Finset α) (K : ℕ) :
    (pool U K).card ≤ (U.card + 1)^K := by
  induction K with
  | zero => simp [pool]
  | succ K ih =>
    rw [pool]
    refine (card_union_le _ _).trans ((Nat.add_le_add le_rfl card_image_le).trans ?_)
    rw [card_product]
    calc
      _ = (pool U K).card * (U.card + 1) := by ring
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

def graph (m : ℕ → ℤ) (g : ℕ) : Finset (ℕ × ℤ) :=
  (nz m g).image (fun i => (i,m i))

theorem read_graph {m m' : ℕ → ℤ} {g i : ℕ} (h : graph m g = graph m' g)
    (hi : i < g) (hne : m i ≠ 0) : m i = m' i := by
  have hm : (i,m i) ∈ graph m g :=
    mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,hne⟩,rfl⟩
  rw [h] at hm
  obtain ⟨j,_,he⟩ := mem_image.mp hm
  have hj : j = i := congrArg Prod.fst he
  subst j
  exact (congrArg Prod.snd he).symm

theorem graph_eq {m m' : ℕ → ℤ} {g : ℕ} (h : graph m g = graph m' g) :
    ∀ i < g, m i = m' i := by
  intro i hi
  by_cases hn : m i = 0
  · by_cases hn' : m' i = 0
    · exact hn.trans hn'.symm
    · exact (read_graph h.symm hi hn').symm
  · exact read_graph h hi hn

def alphabet (g : ℕ) : Finset (ℕ × ℤ) := range g ×ˢ Icc (-6:ℤ) 6

theorem alphabet_card (g : ℕ) : (alphabet g).card = 13*g := by
  have he : (Icc (-6:ℤ) 6).card = 13 := by decide
  rw [alphabet, card_product, he, card_range, mul_comm]

theorem graph_pool {m : ℕ → ℤ} {g K : ℕ}
    (hm : ∀ i < g, |m i| ≤ 6) (hk : (nz m g).card ≤ K) :
    graph m g ∈ pool (alphabet g) K := by
  refine mem_pool ?_ (card_image_le.trans hk)
  intro x hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  have hi := (mem_filter.mp hj).1
  exact mem_product.mpr ⟨hi,mem_Icc.mpr (abs_le.mp (hm j (mem_range.mp hi)))⟩

def Fits (D star : ℤ) (c : ℕ → ℕ) (g : ℕ) (S : Finset (ℕ × ℤ)) (p : ℕ) : Prop :=
  ∃ b m : ℕ → ℤ, Chain D c b m g ∧ b 0 = star*3^p ∧ graph m g = S

def Admits (D star : ℤ) (c : ℕ → ℕ) (g K p : ℕ) : Prop :=
  ∃ b m : ℕ → ℤ, Chain D c b m g ∧ b 0 = star*3^p ∧
    Centered D b g ∧ (nz m g).card ≤ K

/-- At fixed history and fixed next g counts, the exceptional intermediate
odd counts lie in a small set. Counts are bounded before using uniqueness. -/
theorem sparse_count {D star : ℤ} {c : ℕ → ℕ} {g r K : ℕ}
    (hr : 17 ≤ r) (hg : r ≤ 2^g) (hb : ¬ (4:ℤ) ∣ star)
    (hD : 0 < D) (hc : ∀ j < g, c j ≤ 2)
    (S : Finset ℕ) (hS : ∀ p ∈ S, p ≤ 2*r ∧ Admits D star c g K p) :
    S.card ≤ (13*g+1)^K := by
  let U := pool (alphabet g) K
  let F := fun A => S.filter (Fits D star c g A)
  have hsub : S ⊆ U.biUnion F := by
    intro p hp
    obtain ⟨_,b,m,h,h0,hb',hk⟩ := hS p hp
    exact mem_biUnion.mpr ⟨graph m g,graph_pool (carry_bound hD hc h hb') hk,
      mem_filter.mpr ⟨hp,b,m,h,h0,rfl⟩⟩
  have hcard (A : Finset (ℕ × ℤ)) : (F A).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp',b,m,h,h0,he⟩ := mem_filter.mp hp
    obtain ⟨hq',b',m',h',h0',he'⟩ := mem_filter.mp hq
    exact unique_count hr hg hb (hS p hp').1 (hS q hq').1 h h' h0 h0'
      (graph_eq (he.trans he'.symm))
  calc
    _ ≤ ∑ A ∈ U, (F A).card := (card_le_card hsub).trans (by apply card_biUnion_le)
    _ ≤ ∑ _A ∈ U, 1 := sum_le_sum (fun A _ => hcard A)
    _ = U.card := by simp
    _ ≤ _ := by simpa only [alphabet_card] using pool_card (alphabet g) K

end
end CollatzUniformPrefixBound.Carry
