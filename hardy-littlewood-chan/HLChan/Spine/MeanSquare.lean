import MasterPackage.Challengers

/-!
# Chan's mean square for positive, distinct shifts

T. H. Chan, *A note on primes in short intervals*, (2), Conjecture 2,
https://arxiv.org/pdf/math/0503441. We use integer cutoffs and k ≥ 2.
Store each published shift d as h = d - 1. Thus the product at n
uses the forms of H evaluated at n + 1. A common translation just
permutes the forbidden residues at each prime, so the singular factor
is computed on H. Every k-subset has exactly k! orderings.
-/

set_option autoImplicit false
noncomputable section

open Filter MasterPackage.ChallengerDefinitions
open scoped BigOperators Topology

namespace MasterPackage.HardyLittlewood

/-- Error at positive shifts H+1. The starting points are 1 through x. -/
def chanError (H : ShiftPattern) (x : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 x, H.toAffineSystem.mangoldtProduct (n + 1)) -
    (x : ℝ) * H.singularSeries

/-- Ordered distinct tuples, including those with a local obstruction. -/
def chanMoment (k x B : ℕ) : ℝ :=
  (k.factorial : ℝ) *
    ∑ s ∈ (Finset.range B).powersetCard k, (chanError ⟨s⟩ x) ^ 2

/-- The sole conjectural input. The constant and threshold may depend on
k and ε. The same constant and threshold work throughout 1 ≤ B ≤ x. -/
def CX_CHAN_MS : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ B : ℕ, 1 ≤ B → B ≤ x →
      chanMoment k x B ≤ C * (x : ℝ) ^ (1 + ε) * (B : ℝ) ^ k

private theorem sum_from_one (f : ℕ → ℝ) (x : ℕ) :
    (∑ n ∈ Finset.Icc 1 x, f n) = ∑ n ∈ Finset.range x, f (n + 1) := by
  have he : Finset.Icc 1 x = Finset.Ico 1 (x + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  rw [he, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact Finset.sum_congr rfl fun n _ => congrArg f (Nat.add_comm 1 n)

/-- Exact reindexing at x+1. The only omitted term is the start 1. -/
theorem chanError_eq (H : ShiftPattern) (x : ℕ) :
    chanError H x = H.weightedCorrelation (x + 1) -
      H.toAffineSystem.mangoldtProduct 1 - (x : ℝ) * H.singularSeries := by
  unfold chanError ShiftPattern.weightedCorrelation FiniteAffineSystem.weightedCorrelation
  rw [sum_from_one, sum_from_one, Finset.sum_range_succ']
  simp only [zero_add, add_sub_cancel_right]

/-- Every square lies below the moment in any box containing its shifts. -/
theorem chanError_sq_le (H : ShiftPattern) (x B : ℕ)
    (hB : H.shifts ⊆ Finset.range B) :
    (chanError H x) ^ 2 ≤ chanMoment H.shifts.card x B := by
  let f : Finset ℕ → ℝ := fun s => (chanError ⟨s⟩ x) ^ 2
  let T := (Finset.range B).powersetCard H.shifts.card
  have hm : H.shifts ∈ T := Finset.mem_powersetCard.mpr ⟨hB, rfl⟩
  have hf : ∀ s ∈ T, 0 ≤ f s := fun _ _ => sq_nonneg _
  have hone : (1 : ℝ) ≤ (H.shifts.card.factorial : ℝ) := by
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos H.shifts.card)
  change f H.shifts ≤ (H.shifts.card.factorial : ℝ) * ∑ s ∈ T, f s
  exact (Finset.single_le_sum hf hm).trans
    (le_mul_of_one_le_left (Finset.sum_nonneg hf) hone)

/-- A fixed pattern needs only the box one above its largest shift. -/
theorem chanError_sq_bound (h : CX_CHAN_MS) (H : ShiftPattern)
    (hk : 2 ≤ H.shifts.card) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ᶠ x : ℕ in atTop, (chanError H x) ^ 2 ≤ D * (x : ℝ) ^ (1 + ε) := by
  let B := H.shifts.sup (fun a => a) + 1
  have hs : H.shifts ⊆ Finset.range B := by
    intro a ha
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun b : ℕ => b) ha))
  obtain ⟨C, _, hc⟩ := h H.shifts.card hk ε hε
  refine ⟨C * (B : ℝ) ^ H.shifts.card, ?_⟩
  filter_upwards [hc, eventually_ge_atTop B] with x hx hBx
  have hb : 1 ≤ B := Nat.succ_pos _
  exact ((chanError_sq_le H x B hs).trans (hx B hb hBx)).trans_eq (by ring)

end MasterPackage.HardyLittlewood
