import RoyalCourtWOB.PrimeReal.Spine.BX31
import RoyalCourtWOB.PrimeReal.Spine.BX32
import RoyalCourtWOB.PrimeReal.Spine.BX33

/-!
Glue between the arithmetic tail in the prime order and series indexed
by subsequences. No uniform convergence of arbitrary rearrangements
is assumed. The support of each reindexed series is checked.
-/
namespace RoyalCourtWOB.PrimeReal

open scoped Classical
noncomputable section
set_option autoImplicit false

def term (E : Set ℕ) (r : ℕ) : ℝ := if r ∈ E then (weight r : ℝ) else 0
def mass (E : Set ℕ) : ℝ := ∑' r, term E r

theorem term_nonneg (E : Set ℕ) (r : ℕ) : 0 ≤ term E r := by
  unfold term
  split
  · exact_mod_cast weight_nonneg r
  · exact le_rfl

theorem shifted (E : Set ℕ) {N : ℕ} (hN : 0 < N) :
    Summable (fun i => term E (i+(N+1))) ∧
    (∑' i, term E (i+(N+1))) ≤ (tailCap N : ℝ) := by
  have he : (fun i => term E (i+(N+1))) =
      (fun i : ℕ => if N+i+1 ∈ E then (weight (N+i+1) : ℝ) else 0) := by
    funext i
    simp only [term,show i+(N+1) = N+i+1 by omega]
  rw [he]
  exact ⟨(BX31_tail E hN).1, (BX31_tail E hN).2.2⟩

theorem summable_term (E : Set ℕ) : Summable (term E) :=
  (summable_nat_add_iff (1+1) (f := term E)).mp (shifted E (N := 1) (by decide)).1

theorem mass_remainder (E : Set ℕ) {N : ℕ} (hn : 0 < N) :
    0 ≤ mass E - ∑ r ∈ Finset.range (N+1), term E r ∧
    mass E - ∑ r ∈ Finset.range (N+1), term E r ≤ (tailCap N : ℝ) := by
  have eq := (summable_term E).sum_add_tsum_nat_add (N+1)
  have he : mass E - ∑ r ∈ Finset.range (N+1), term E r =
      ∑' i, term E (i+(N+1)) := by
    unfold mass
    linarith only [eq]
  rw [he]
  exact ⟨tsum_nonneg (fun _ => term_nonneg _ _), (shifted E hn).2⟩

theorem mass_small {E : Set ℕ} (h : ∀ r ∈ E, 2^50 < r) :
    0 ≤ mass E ∧ mass E ≤ 1 / 4 := by
  refine ⟨tsum_nonneg (term_nonneg E), ?_⟩
  have e : ∑ r ∈ Finset.range (2^50+1), term E r = 0 := by
    refine Finset.sum_eq_zero ?_
    intro r hr
    have hu := Finset.mem_range.mp hr
    exact if_neg (show r ∉ E from fun he => (Nat.not_lt_of_ge
      (Nat.le_of_lt_succ hu)) (h r he))
  have hh := (mass_remainder E (N := 2^50) (by positivity)).2
  rw [e, sub_zero] at hh
  exact hh.trans (by exact_mod_cast (BX31_initial_cap.1.trans BX31_initial_cap.2.le))

theorem mass_union {A B : Set ℕ} (h : Disjoint A B) :
    mass (A ∪ B) = mass A + mass B := by
  unfold mass
  rw [← (summable_term A).tsum_add (summable_term B)]
  apply tsum_congr
  intro i
  by_cases ha : i ∈ A
  · simp [term, ha, Set.disjoint_left.mp h ha]
  · by_cases hb : i ∈ B <;> simp [term, ha, hb]

theorem term_image {e : ℕ → ℕ} (he : Function.Injective e) (A : Set ℕ) (i : ℕ) :
    term (e '' A) (e i) = if i ∈ A then (weight (e i) : ℝ) else 0 := by
  have h : e i ∈ e '' A ↔ i ∈ A := by
    constructor
    · rintro ⟨j,hj,hji⟩
      exact he hji ▸ hj
    · exact fun hi => ⟨i,hi,rfl⟩
  simp only [term,h]

theorem mass_image {e : ℕ → ℕ} (he : Function.Injective e) (A : Set ℕ) :
    mass (e '' A) = ∑' n, if n ∈ A then (weight (e n) : ℝ) else 0 := by
  have h : Function.support (term (e '' A)) ⊆ Set.range e := by
    intro x hx
    by_contra hn
    have hm : x ∉ e '' A := fun ⟨i,_,heq⟩ => hn ⟨i,heq⟩
    exact hx (if_neg hm)
  unfold mass
  rw [← he.tsum_eq h]
  exact tsum_congr (term_image he A)

theorem mass_code {e : ℕ → ℕ} (he : Function.Injective e) (A : Set ℕ) :
    mass (e '' A) = z (weight ∘ e) A := by
  rw [mass_image he]
  apply tsum_congr
  intro i
  by_cases hi : i ∈ A <;> simp [digit,hi]

theorem summable_weights {e : ℕ → ℕ} (he : Function.Injective e) :
    Summable (fun n => (weight (e n) : ℝ)) := by
  have hz : ∀ r ∉ Set.range e, term (Set.range e) r = 0 :=
    fun _ hr => if_neg hr
  have h := (he.summable_iff hz).mpr (summable_term (Set.range e))
  have heq : term (Set.range e) ∘ e = (fun n => (weight (e n) : ℝ)) := by
    funext n
    exact if_pos (show e n ∈ Set.range e from ⟨n,rfl⟩)
  rw [← heq]
  exact h

/-- Finite witnesses for (51). These refer only to counts, order and
locations, so do not postulate a summability or overlap inequality. -/
structure ReserveIndices (e : ℕ → ℕ) : Prop where
  increasing : StrictMono e
  roots : ∀ i, Root (e i)
  first : ∀ i < 7167, e i ≤ 2^24
  later : ∀ n : ℕ, ∃ K : ℕ, 0 < K ∧
    ∀ i < 2*K^2, e (n+1+i) ≤ K * e n

theorem indexed_prefix {e : ℕ → ℕ} (he : Function.Injective e) (m : ℕ) :
    ((∑ r ∈ (Finset.range m).image e, weight r : ℚ) : ℝ) ≤
      ∑' i, (weight (e i) : ℝ) := by
  rw [Finset.sum_image (fun _ _ _ _ h => he h)]
  push_cast
  exact (summable_weights he).sum_le_tsum (Finset.range m)
    (fun i _ => by exact_mod_cast weight_nonneg (e i))

theorem ReserveIndices.filling {e : ℕ → ℕ} (h : ReserveIndices e) :
    Filler (fun i => (weight (e i) : ℝ)) ∧ 1 ≤ (∑' i, (weight (e i) : ℝ)) := by
  have h2 (i : ℕ) : 2 ≤ e i := le_trans (by decide : 2 ≤ 2^20) (h.roots i).1.le
  refine ⟨⟨fun i => by exact_mod_cast weight_pos (h2 i),
    summable_weights h.increasing.injective, ?_⟩, ?_⟩
  · intro n
    obtain ⟨K,hK,hb⟩ := h.later n
    let j := fun i : ℕ => e (n+1+i)
    have hj : Function.Injective j := by
      intro i k heq
      exact Nat.add_left_cancel (h.increasing.injective heq)
    have hs := BX31_overlap (h2 n) hK ((Finset.range (2*K^2)).image j)
      (by rw [Finset.card_image_of_injective _ hj, Finset.card_range])
      (by
        intro q hq
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
        exact ⟨h.increasing (show n < n+1+i by omega),hb i (Finset.mem_range.mp hi)⟩)
    exact le_trans (by exact_mod_cast hs) (indexed_prefix hj (2*K^2))
  · have hs := BX31_initial_mass ((Finset.range 7167).image e)
      (by rw [Finset.card_image_of_injective _ h.increasing.injective, Finset.card_range])
      (by
        intro q hq
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
        exact ⟨h2 i,h.first i (Finset.mem_range.mp hi)⟩)
    exact le_trans (by exact_mod_cast hs.le) (indexed_prefix h.increasing.injective 7167)

end
end RoyalCourtWOB.PrimeReal
