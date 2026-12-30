import CollatzReciprocal20.Spine.CarryBudget

/-!
Finite signed carry records for BXM.2. Only a nonzero head consumes
one unit of the budget. The trace of an actual sequence is stored in
chronological order, starting at an arbitrary deterministic index.
-/

set_option maxHeartbeats 1500000

namespace CollatzRS20
open Finset

def carryAlphabet : Finset ℤ :=
  {-6, -5, -4, -3, -2, -1, 1, 2, 3, 4, 5, 6}

theorem carryAlphabet_card : carryAlphabet.card = 12 := by decide

theorem mem_carryAlphabet {c : ℤ} :
    c ∈ carryAlphabet ↔ c ≠ 0 ∧ |c| ≤ 6 := by
  simp only [carryAlphabet, mem_insert, mem_singleton, abs_le]
  omega

def carryWeight : List ℤ → ℕ
  | [] => 0
  | c :: w => carryWeight w + if c = 0 then 0 else 1

def carryRecords : ℕ → ℕ → Finset (List ℤ)
  | 0, _ => {[]}
  | g+1, 0 => (carryRecords g 0).image (List.cons 0)
  | g+1, J+1 =>
      (carryRecords g (J+1)).image (List.cons 0) ∪
        (carryAlphabet ×ˢ carryRecords g J).image (fun p => p.1 :: p.2)

private theorem zero_head_iff (c : ℤ) (w : List ℤ) (s : Finset (List ℤ)) :
    c :: w ∈ s.image (List.cons 0) ↔ c = 0 ∧ w ∈ s := by
  constructor
  · intro hm
    obtain ⟨v,hv,he⟩ := mem_image.mp hm
    obtain ⟨hc,hw⟩ := List.cons.inj he
    exact ⟨hc.symm, hw ▸ hv⟩
  · rintro ⟨rfl,hw⟩
    exact mem_image.mpr ⟨w,hw,rfl⟩

private theorem signed_head_iff (c : ℤ) (w : List ℤ) (s : Finset (List ℤ)) :
    c :: w ∈ (carryAlphabet ×ˢ s).image (fun p => p.1 :: p.2) ↔
      c ∈ carryAlphabet ∧ w ∈ s := by
  constructor
  · intro hm
    obtain ⟨⟨d,v⟩,hp,he⟩ := mem_image.mp hm
    change d :: v = c :: w at he
    obtain ⟨rfl,rfl⟩ := List.cons.inj he
    exact mem_product.mp hp
  · rintro ⟨hc,hw⟩
    exact mem_image.mpr ⟨(c,w),mem_product.mpr ⟨hc,hw⟩,rfl⟩

/-- All and only the g-letter records with |c| ≤ 6 and at most J
nonzero letters are represented. -/
theorem mem_carryRecords {g J : ℕ} {w : List ℤ} :
    w ∈ carryRecords g J ↔
      w.length = g ∧ (∀ c ∈ w, |c| ≤ 6) ∧ carryWeight w ≤ J := by
  induction g generalizing J w with
  | zero =>
    cases w <;> simp [carryRecords, carryWeight]
  | succ g ih =>
    cases w with
    | nil =>
      cases J <;> simp [carryRecords, mem_image]
    | cons c w =>
      cases J with
      | zero =>
        rw [carryRecords, zero_head_iff, ih]
        by_cases hc : c = 0
        · subst c
          simp [carryWeight, show (0 : ℤ) ≤ 6 by decide]
        · simp [carryWeight, hc]
      | succ J =>
        rw [carryRecords, mem_union, zero_head_iff, signed_head_iff, mem_carryAlphabet, ih, ih]
        by_cases hc : c = 0
        · subst c
          simp [carryWeight, show (0 : ℤ) ≤ 6 by decide]
        · simp [carryWeight, hc] <;> tauto

theorem carryRecords_card (g J : ℕ) :
    (carryRecords g J).card ≤ recordBudget g J := by
  induction g generalizing J with
  | zero => simp [carryRecords, recordBudget]
  | succ g ih =>
    cases J with
    | zero =>
      have hzero : recordBudget g 0 = 1 := by cases g <;> simp [recordBudget]
      rw [carryRecords, recordBudget]
      exact card_image_le.trans ((ih 0).trans hzero.le)
    | succ J =>
      rw [carryRecords, recordBudget]
      refine (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (ih (J+1))) ?_)
      refine card_image_le.trans ?_
      rw [card_product, carryAlphabet_card]
      exact Nat.mul_le_mul_left 12 (ih J)

/-- Read g consecutive carries from a sequence, starting at u. -/
def carryRecordOf (f : ℕ → ℤ) : ℕ → ℕ → List ℤ
  | _, 0 => []
  | u, g+1 => f u :: carryRecordOf f (u+1) g

private theorem carryRecordOf_stats (f : ℕ → ℤ) (u g : ℕ)
    (hb : ∀ t < g, |f (u+t)| ≤ 6) :
    (carryRecordOf f u g).length = g ∧
    (∀ c ∈ carryRecordOf f u g, |c| ≤ 6) ∧
    carryWeight (carryRecordOf f u g) =
      ∑ t ∈ range g, if f (u+t) = 0 then 0 else 1 := by
  induction g generalizing u with
  | zero => simp [carryRecordOf, carryWeight]
  | succ g ih =>
    have htail (t : ℕ) (ht : t < g) : |f (u+1+t)| ≤ 6 := by
      rw [show u+1+t = u+(t+1) by omega]
      exact hb (t+1) (by omega)
    obtain ⟨hl,ha,hw⟩ := ih (u+1) htail
    rw [carryRecordOf]
    refine ⟨by rw [List.length_cons,hl], ?_, ?_⟩
    · intro c hc
      rcases List.mem_cons.mp hc with he | hm
      · rw [he]
        simpa using hb 0 (by omega)
      · exact ha c hm
    · rw [carryWeight, hw, sum_range_succ']
      have he : (∑ t ∈ range g, if f (u+1+t) = 0 then (0 : ℕ) else 1) =
          ∑ t ∈ range g, if f (u+(t+1)) = 0 then 0 else 1 := by
        refine sum_congr rfl ?_
        intro t _
        rw [show u+1+t = u+(t+1) by omega]
      simp only [he, Nat.add_zero]

theorem carryRecordOf_mem (f : ℕ → ℤ) (u g J : ℕ)
    (hb : ∀ t < g, |f (u+t)| ≤ 6)
    (hs : (∑ t ∈ range g, if f (u+t) = 0 then 0 else 1) ≤ J) :
    carryRecordOf f u g ∈ carryRecords g J := by
  obtain ⟨hl,ha,hw⟩ := carryRecordOf_stats f u g hb
  exact mem_carryRecords.mpr ⟨hl,ha,hw.trans_le hs⟩

/-- The decoder may depend on the outside bits, but it is fixed for all
words in this block. Distinct signed records may decode to the same value. -/
theorem carry_block_budget {g K J b : ℕ} (hg : 27 * K * 24^J ≤ g+3)
    (hb : ¬ 4 ∣ b) (decode : List ℤ → ℕ) (s : Finset (BWord (2 * 4^g)))
    (h : ∀ w ∈ s, ∃ (f : ℕ → ℤ) (u : ℕ),
      (∀ t < g+3, |f (u+t)| ≤ 6) ∧
      (∑ t ∈ range (g+3), if f (u+t) = 0 then 0 else 1) ≤ J ∧
      decode (carryRecordOf f u (g+3)) = (b * 3 ^ wordOnes w) % 4^(g+3)) :
    K * s.card ≤ 4^(4^g) := by
  let codes := (carryRecords (g+3) J).image decode
  have hc : codes.card ≤ recordBudget (g+3) J :=
    card_image_le.trans (carryRecords_card (g+3) J)
  have hs : s ⊆ sparseWords (4^g) (g+3) b codes := by
    intro w hw
    obtain ⟨f,u,ha,hn,he⟩ := h w hw
    exact mem_filter.mpr ⟨mem_univ _, mem_image.mpr
      ⟨carryRecordOf f u (g+3), carryRecordOf_mem f u (g+3) J ha hn, he⟩⟩
  exact (Nat.mul_le_mul_left K (card_le_card hs)).trans (sparse_budget hg hb codes hc)

end CollatzRS20
