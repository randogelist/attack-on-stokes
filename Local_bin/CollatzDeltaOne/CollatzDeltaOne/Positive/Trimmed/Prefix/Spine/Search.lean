import CollatzDeltaOne.Positive.Trimmed.Prefix.Spine.Blocks

/-!
For a fixed denominator the successful times form a final interval.
The finite search is defined even for denominators that do not work.
-/
namespace CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
open Finset
set_option autoImplicit false

def First (c : ℕ) (σ : ℕ → ℕ) : Prop :=
  Monotone σ ∧ ∀ X T : ℕ, σ X ≤ T ↔ check c X T = true

theorem first_iff (c : ℕ) : Counts c ↔ ∃! σ : ℕ → ℕ, First c σ := by
  rw [counts_iff_check]
  constructor
  · intro h
    let σ : ℕ → ℕ := fun X => Nat.find (h X)
    have hs (X : ℕ) : check c X (σ X) = true := Nat.find_spec (h X)
    have hf (X T : ℕ) : σ X ≤ T ↔ check c X T = true :=
      ⟨fun ht => check_mono le_rfl ht (hs X), fun ht => Nat.find_min' (h X) ht⟩
    refine ⟨σ, ⟨?_,hf⟩, ?_⟩
    · intro X Y hxy
      exact (hf X (σ Y)).mpr (check_mono hxy le_rfl (hs Y))
    · intro ρ hρ
      funext X
      exact le_antisymm ((hρ.2 X (σ X)).mpr (hs X))
        ((hf X (ρ X)).mpr ((hρ.2 X (ρ X)).mp le_rfl))
  · rintro ⟨σ,hσ,_⟩ X
    exact ⟨σ X, (hσ.2 X (σ X)).mp le_rfl⟩

/-- Least passing time no larger than B. The empty result only concerns
the requested budget. -/
def search (c X B : ℕ) : Option ℕ :=
  if X = 0 ∨ X < c then some 0
  else if c ≤ 1 ∨ B = 0 then none
  else
    let S := (range (B+1)).filter (fun t => reducedCheck c X t = true)
    if h : S.Nonempty then some (S.min' h) else none

theorem search_spec {c : ℕ} {σ : ℕ → ℕ} (hσ : First c σ) (X B : ℕ) :
    search c X B = if σ X ≤ B then some (σ X) else none := by
  by_cases h0 : X = 0 ∨ X < c
  · have hz := Nat.eq_zero_of_le_zero ((hσ.2 X 0).mpr ((check_time_zero c X).mpr h0))
    rw [search, if_pos h0, hz, if_pos (Nat.zero_le B)]
  rw [search, if_neg h0]
  by_cases hb : c ≤ 1 ∨ B = 0
  · have hnot : ¬ σ X ≤ B := by
      intro hle
      have hpass := (hσ.2 X B).mp hle
      rw [← reducedCheck_eq, reducedCheck, if_neg h0, if_pos hb] at hpass
      exact (by decide : false ≠ true) hpass
    rw [if_pos hb, if_neg hnot]
  rw [if_neg hb]
  let S := (range (B+1)).filter (fun t => reducedCheck c X t = true)
  have hm (t : ℕ) : t ∈ S ↔ t ≤ B ∧ σ X ≤ t := by
    unfold S
    rw [mem_filter, mem_range, Nat.lt_succ_iff, reducedCheck_eq, hσ.2 X t]
  change (if h : S.Nonempty then some (S.min' h) else none) = _
  by_cases hs : σ X ≤ B
  · have ht := (hm (σ X)).mpr ⟨hs,le_rfl⟩
    have hn : S.Nonempty := ⟨σ X,ht⟩
    rw [dif_pos hn, if_pos hs]
    exact congrArg some (le_antisymm (min'_le S _ ht) ((hm _).mp (min'_mem S hn)).2)
  · have hn : ¬ S.Nonempty := by
      rintro ⟨t,ht⟩
      obtain ⟨hu,hl⟩ := (hm t).mp ht
      exact hs (hl.trans hu)
    rw [dif_neg hn, if_neg hs]

theorem positive_iff_first :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ c : ℕ, 0 < c ∧ ∃! σ : ℕ → ℕ, First c σ := by
  rw [positive_iff_counts]
  exact exists_congr fun c => and_congr_right fun _ => first_iff c

#print axioms first_iff
#print axioms search_spec
#print axioms positive_iff_first
end CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
