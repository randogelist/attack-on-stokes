import AlgebraicNormality.Spine.Greedy

/-! A finite disjoint-copy count. No prime distribution bound is used. -/
noncomputable section
namespace AlgebraicNormality.Analytic
open Finset Filter Topology
set_option autoImplicit false

/-- A common start carries a different disjoint later copy for each label. -/
def Simultaneous {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (k : ℕ) (Q : Finset ℕ) (i : ℕ) : Prop :=
  ∃ f : ℕ → ℕ,
    (∀ q ∈ Q, i < f q ∧ i + k ≤ f q ∧ f q < b ^ k ∧
      3 * q ∣ f q - i ∧ digits hb x k (f q) = digits hb x k i) ∧
    ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → separated k (f q) (f p)

open scoped Classical in
def retained {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (k : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  (range (b ^ k)).filter (fun i => ¬ Simultaneous hb x k Q i)

/-- Equation (66). The numerator counts the complement of the retained starts. -/
def VanishingCopies {b : ℕ} (hb : 2 ≤ b) (x : ℝ) : Prop :=
  ∃ B : ℕ, 2 ≤ B ∧
    Tendsto (fun k : ℕ =>
      (((range (b ^ k) \ retained hb x k (roots b B k)).card : ℝ) / ↑(b ^ k)))
      atTop (𝓝 0)

def WX01 : Prop :=
  ∀ x : ℝ, IsIrrationalAlgebraic x → ∀ (b : ℕ) (hb : 2 ≤ b), VanishingCopies hb x

private def later (U : Finset ℕ) (i q : ℕ) : Finset ℕ :=
  U.filter (fun j => i < j ∧ i ≡ j [MOD 3 * q])

private lemma later_rank {U : Finset ℕ} {i j q : ℕ}
    (hj : j ∈ U) (hlt : i < j) (hmod : i ≡ j [MOD 3 * q]) :
    (later U j q).card < (later U i q).card := by
  apply card_lt_card
  constructor
  · intro l hl
    obtain ⟨hlU, hjl, h⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨hlU, hlt.trans hjl, hmod.trans h⟩
  · intro hs
    have hj' : j ∈ later U i q := mem_filter.mpr ⟨hj, hlt, hmod⟩
    exact lt_irrefl j (mem_filter.mp (hs hj')).2.1

/-- Charge a failing start to a label, a residue and its rank in that residue. -/
private lemma rank_count (U Q : Finset ℕ) (L : ℕ)
    (hq : ∀ q ∈ Q, 0 < 3 * q ∧ 3 * q ≤ L)
    (hf : ∀ i ∈ U, ∃ q ∈ Q, (later U i q).card < Q.card) :
    U.card ≤ Q.card * (L * Q.card) := by
  classical
  have hex : ∀ i, ∃ q, i ∈ U → q ∈ Q ∧ (later U i q).card < Q.card := by
    intro i
    by_cases h : i ∈ U
    · obtain ⟨q, hq', hl⟩ := hf i h
      exact ⟨q, fun _ => ⟨hq', hl⟩⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose q hq' using hex
  let code := fun i => (q i, i % (3 * q i), (later U i (q i)).card)
  let box := Q ×ˢ (range L ×ˢ range Q.card)
  have hc : U.card ≤ box.card := by
    apply Finset.card_le_card_of_injOn code
    · intro i hi
      obtain ⟨hmem, hl⟩ := hq' i hi
      have hb := hq _ hmem
      exact mem_product.mpr ⟨hmem, mem_product.mpr
        ⟨mem_range.mpr ((Nat.mod_lt i hb.1).trans_le hb.2), mem_range.mpr hl⟩⟩
    · intro i hi j hj he
      simp only [code, Prod.mk.injEq] at he
      obtain ⟨heq, hmod, hec⟩ := he
      rw [heq] at hmod hec
      have hm : i ≡ j [MOD 3 * q j] := hmod
      rcases lt_trichotomy i j with hij | hij | hij
      · exact ((later_rank hj hij hm).ne hec.symm).elim
      · exact hij
      · exact ((later_rank hi hij hm.symm).ne hec).elim
  simpa only [box, card_product, card_range] using hc

private lemma shortage {b : ℕ} {hb : 2 ≤ b} {x : ℝ} {k : ℕ}
    {Q U : Finset ℕ} (hspace : ∀ q ∈ Q, 2 * k ≤ 3 * q)
    (hu : U ⊆ retained hb x k Q)
    (hw : ∀ i ∈ U, ∀ j ∈ U, digits hb x k j = digits hb x k i)
    (i : ℕ) (hi : i ∈ U) :
    ∃ q ∈ Q, (later U i q).card < Q.card := by
  classical
  by_contra! h
  have hs : ∀ q ∈ Q, ∀ a ∈ later U i q, ∀ d ∈ later U i q, a ≠ d →
      separated (2*k) a d := by
    intro q hq a ha d hd had
    have hmod : a ≡ d [MOD 3*q] :=
      (mem_filter.mp ha).2.2.symm.trans (mem_filter.mp hd).2.2
    have hbound := hspace q hq
    rcases lt_or_gt_of_ne had with lt | gt
    · have hstep := hmod.add_le_of_lt lt
      exact Or.inl (by omega)
    · have hstep := hmod.symm.add_le_of_lt gt
      exact Or.inr (by omega)
  obtain ⟨f, hf, hdis⟩ := chooseSeparated k Q (later U i) h hs
  apply (mem_filter.mp (hu hi)).2
  refine ⟨f, ?_, hdis⟩
  intro q hq
  obtain ⟨hfU, hlt, hmod⟩ := mem_filter.mp (hf q hq)
  have hstep := hmod.add_le_of_lt hlt
  have hbound := hspace q hq
  exact ⟨hlt, by omega, mem_range.mp (mem_filter.mp (hu hfU)).1,
    hmod.dvd', hw i hi _ hfU⟩

/-- BX11, finite simultaneous version. The bound also covers the empty family. -/
theorem retained_bound {b : ℕ} (hb : 2 ≤ b) (x : ℝ) (k : ℕ)
    (Q : Finset ℕ) (L : ℕ) (hspace : ∀ q ∈ Q, 2 * k ≤ 3 * q)
    (hq : ∀ q ∈ Q, 0 < 3 * q ∧ 3 * q ≤ L) (w : Word b k) :
    ((retained hb x k Q).filter (fun i => digits hb x k i = w)).card ≤
      Q.card * (L * Q.card) := by
  classical
  apply rank_count _ Q L hq
  refine shortage (hb := hb) (x := x) hspace (filter_subset _ _) ?_
  intro i hi j hj
  exact (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm

/-- The diagonal copy hypothesis leaves an o(1) discarded fraction.
A loose constant avoids any asymptotic prime-count hypothesis. -/
theorem trimmed_of_copies {b : ℕ} {hb : 2 ≤ b} {x : ℝ}
    (h : VanishingCopies hb x) : Trimmed hb x := by
  classical
  obtain ⟨B, hB, hlim⟩ := h
  refine ⟨54, B+B+B, fun k => retained hb x k (roots b B k),
    fun k => filter_subset _ _, hlim, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
  intro w
  have hkB : k ≤ k ^ B := by
    simpa using Nat.pow_le_pow_right hk (show 1 ≤ B by omega)
  have hc : (roots b B k).card ≤ 3 * k ^ B := by
    have hsub : roots b B k ⊆ range (2 * k ^ B + 1) := by
      intro q hq
      exact mem_range.mpr (Nat.lt_succ_of_le (roots_bounds hq).2)
    have hcard := card_le_card hsub
    rw [card_range] at hcard
    omega
  calc
    _ ≤ (roots b B k).card * (6 * k ^ B * (roots b B k).card) := by
      apply retained_bound
      · intro q hq
        have hmin := (roots_bounds hq).1
        omega
      · intro q hq
        obtain ⟨ha, hd⟩ := roots_bounds hq
        constructor <;> omega
    _ ≤ (3 * k ^ B) * (6 * k ^ B * (3 * k ^ B)) :=
      Nat.mul_le_mul hc (Nat.mul_le_mul_left _ hc)
    _ = _ := by rw [pow_add, pow_add]; ring

end AlgebraicNormality.Analytic
end
