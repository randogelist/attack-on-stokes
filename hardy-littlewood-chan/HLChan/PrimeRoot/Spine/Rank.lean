import HLChan.PrimeRoot.Spine.Sparse

/-!
The binary code fixes a rank without a choice of enumeration. Every roster
row occurs once before padding. Cyclic padding to the next power of two
changes any sum of nonnegative terms by at most a factor of two.
-/

open MasterPackage.HardyLittlewood.Composite194

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open scoped Classical BigOperators

namespace MasterPackage.HardyLittlewood.PrimeRoot

private theorem code_lt {n : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.range n) :
    rowCode D < 2 ^ n := by
  have he : (∑ i ∈ Finset.range n, (2 : ℕ) ^ i) + 1 = 2 ^ n := by
    clear hD
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hs : rowCode D ≤ ∑ i ∈ Finset.range n, (2 : ℕ) ^ i :=
    Finset.sum_le_sum_of_subset_of_nonneg hD fun _ _ _ => Nat.zero_le _
  omega

private theorem code_high {n : ℕ} {D : Finset ℕ} (hn : n ∈ D) :
    rowCode D = 2 ^ n + rowCode (D.erase n) := by
  have hne : n ∉ D.erase n := by simp
  calc
    _ = rowCode (insert n (D.erase n)) := by rw [Finset.insert_erase hn]
    _ = _ := by
      unfold rowCode
      rw [Finset.sum_insert hne]

private theorem erase_top {n : ℕ} {D : Finset ℕ} (hD : D ⊆ Finset.range (n + 1)) :
    D.erase n ⊆ Finset.range n := by
  intro i hi
  obtain ⟨hne, him⟩ := Finset.mem_erase.mp hi
  have hlt := Finset.mem_range.mp (hD him)
  exact Finset.mem_range.mpr (by omega)

private theorem code_inj_below (n : ℕ) {D E : Finset ℕ}
    (hD : D ⊆ Finset.range n) (hE : E ⊆ Finset.range n)
    (he : rowCode D = rowCode E) : D = E := by
  induction n generalizing D E with
  | zero =>
    ext i
    constructor
    · intro hi
      have := Finset.mem_range.mp (hD hi)
      omega
    · intro hi
      have := Finset.mem_range.mp (hE hi)
      omega
  | succ n ih =>
    have hd := erase_top hD
    have hh := erase_top hE
    by_cases h : n ∈ D
    · rw [code_high h] at he
      by_cases h' : n ∈ E
      · rw [code_high h'] at he
        have hsub := ih hd hh (Nat.add_left_cancel he)
        calc
          _ = insert n (D.erase n) := (Finset.insert_erase h).symm
          _ = insert n (E.erase n) := by rw [hsub]
          _ = _ := Finset.insert_erase h'
      · rw [Finset.erase_eq_of_notMem h'] at hh
        have := code_lt hh
        omega
    · rw [Finset.erase_eq_of_notMem h] at hd
      by_cases h' : n ∈ E
      · rw [code_high h'] at he
        have := code_lt hd
        omega
      · rw [Finset.erase_eq_of_notMem h'] at hh
        exact ih hd hh he

theorem rowCode_injective : Function.Injective rowCode := by
  intro D E he
  let n := max (D.sup id) (E.sup id) + 1
  refine code_inj_below n ?_ ?_ he
  · intro i hi
    have h : i ≤ D.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h.trans (le_max_left _ _)))
  · intro i hi
    have h : i ≤ E.sup id := Finset.le_sup (f := id) hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (h.trans (le_max_right _ _)))

variable {k t U : ℕ} {D E : Finset ℕ}

theorem rowRank_lt_card (hD : D ∈ roster k t U) :
    rowRank k t U D < (roster k t U).card := by
  let A := (roster k t U).filter (fun F => rowCode F < rowCode D)
  change A.card < (roster k t U).card
  by_contra h
  have hs : A ⊆ roster k t U := Finset.filter_subset _ _
  have hx : D ∈ A := by rw [Finset.eq_of_subset_of_card_le hs (le_of_not_gt h)]; exact hD
  exact (lt_irrefl _) (Finset.mem_filter.mp hx).2

theorem rowRank_strict (hD : D ∈ roster k t U) (hlt : rowCode D < rowCode E) :
    rowRank k t U D < rowRank k t U E := by
  let A := (roster k t U).filter (fun F => rowCode F < rowCode D)
  let B := (roster k t U).filter (fun F => rowCode F < rowCode E)
  have hs : A ⊆ B := by
    intro F hF
    obtain ⟨hm, hf⟩ := Finset.mem_filter.mp hF
    exact Finset.mem_filter.mpr ⟨hm, lt_trans hf hlt⟩
  have hB : D ∈ B := Finset.mem_filter.mpr ⟨hD, hlt⟩
  change A.card < B.card
  by_contra h
  have hx : D ∈ A := by rw [Finset.eq_of_subset_of_card_le hs (le_of_not_gt h)]; exact hB
  exact (lt_irrefl _) (Finset.mem_filter.mp hx).2

theorem rowRank_inj (k t U : ℕ) :
    Set.InjOn (rowRank k t U) (↑(roster k t U) : Set (Finset ℕ)) := by
  intro D hD E hE he
  change D ∈ roster k t U at hD
  change E ∈ roster k t U at hE
  rcases lt_trichotomy (rowCode D) (rowCode E) with h | h | h
  · exact False.elim ((rowRank_strict hD h).ne he)
  · exact rowCode_injective h
  · exact False.elim ((rowRank_strict hE h).ne he.symm)

theorem orderedRow_rank (hD : D ∈ roster k t U) :
    orderedRow k t U (rowRank k t U D) = D := by
  have hf : (roster k t U).filter (fun E => rowRank k t U E = rowRank k t U D) =
      {D} := by
    ext E
    rw [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact fun h => rowRank_inj k t U h.1 hD h.2
    · rintro rfl
      exact ⟨hD, rfl⟩
  rw [orderedRow, hf] <;> simp

theorem rowRank_image (k t U : ℕ) :
    (roster k t U).image (rowRank k t U) = Finset.range (roster k t U).card := by
  let A := (roster k t U).image (rowRank k t U)
  have hs : A ⊆ Finset.range (roster k t U).card := by
    intro i hi
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (rowRank_lt_card hD)
  have hu : roster k t U ⊆ A.image (orderedRow k t U) := by
    intro D hD
    exact Finset.mem_image.mpr
      ⟨_, Finset.mem_image.mpr ⟨D, hD, rfl⟩, orderedRow_rank hD⟩
  refine Finset.eq_of_subset_of_card_le hs ?_
  rw [Finset.card_range]
  exact (Finset.card_le_card hu).trans Finset.card_image_le

theorem orderedRow_spec {i : ℕ} (hi : i < (roster k t U).card) :
    orderedRow k t U i ∈ roster k t U ∧ rowRank k t U (orderedRow k t U i) = i := by
  have h := Finset.mem_range.mpr hi
  rw [← rowRank_image k t U] at h
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp h
  rw [orderedRow_rank hD]
  exact ⟨hD, rfl⟩

theorem orderedRow_sum (k t U : ℕ) (g : Finset ℕ → ℝ) :
    (∑ i ∈ Finset.range (roster k t U).card, g (orderedRow k t U i)) =
    ∑ D ∈ roster k t U, g D := by
  rw [← rowRank_image k t U, Finset.sum_image (rowRank_inj k t U)]
  refine Finset.sum_congr rfl ?_
  intro D hD
  rw [orderedRow_rank hD]

private theorem cyclic_pad_bounds {n m : ℕ} (hlo : n ≤ m) (hhi : m ≤ 2 * n)
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) :
    (∑ i ∈ Finset.range n, g i) ≤ (∑ i ∈ Finset.range m, g ((i % m) % n)) ∧
    (∑ i ∈ Finset.range m, g ((i % m) % n)) ≤ 2 * ∑ i ∈ Finset.range n, g i := by
  let f (i : ℕ) := g (i % n)
  have hm : (∑ i ∈ Finset.range m, g ((i % m) % n)) = ∑ i ∈ Finset.range m, f i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    unfold f
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  have hn : (∑ i ∈ Finset.range n, g i) = ∑ i ∈ Finset.range n, f i := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    unfold f
    rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
  have he : (∑ i ∈ Finset.range (n + n), f i) = 2 * ∑ i ∈ Finset.range n, f i := by
    have hp (i : ℕ) : f (n + i) = f i := by
      unfold f
      rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]
    rw [Finset.sum_range_add, two_mul]
    simp only [hp]
  rw [hm, hn]
  constructor
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlo) fun _ _ _ => hg _
  · rw [← he]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (show m ≤ n + n by omega)) fun _ _ _ => hg _

theorem roster_pad_bounds (k t U : ℕ) (hn : 1 ≤ (roster k t U).card)
    (g : Finset ℕ → ℝ) (hg : ∀ D, 0 ≤ g D) :
    (∑ D ∈ roster k t U, g D) ≤
      (∑ i ∈ Finset.range (padSize k t U),
        g (orderedRow k t U ((i % padSize k t U) % (roster k t U).card))) ∧
    (∑ i ∈ Finset.range (padSize k t U),
        g (orderedRow k t U ((i % padSize k t U) % (roster k t U).card))) ≤
      2 * ∑ D ∈ roster k t U, g D := by
  obtain ⟨hl, hh, _⟩ := width_spec _ hn
  have h := cyclic_pad_bounds hl hh (fun i => g (orderedRow k t U i)) (fun _ => hg _)
  rw [orderedRow_sum k t U g] at h
  exact h

end MasterPackage.HardyLittlewood.PrimeRoot
