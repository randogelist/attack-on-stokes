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

/-- Search the inclusive interval [lo, lo+w]. The first argument supplies
structural fuel. Only the half containing the first success is visited. -/
private def bisect (p : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | _+1, lo, 0 => lo
  | fuel+1, lo, w+1 =>
    let m := w/2
    if p (lo+m) = true then bisect p fuel lo m
    else bisect p fuel (lo+m+1) (w-m)

private theorem bisect_spec (p : ℕ → Bool) (k : ℕ)
    (hp : ∀ t, k ≤ t ↔ p t = true) (fuel lo w : ℕ)
    (hw : w ≤ fuel) (hl : lo ≤ k) (hu : k ≤ lo+w) :
    bisect p fuel lo w = k := by
  induction fuel generalizing lo w with
  | zero =>
    have hz := Nat.eq_zero_of_le_zero hw
    subst w
    exact le_antisymm hl hu
  | succ fuel ih =>
    cases w with
    | zero => exact le_antisymm hl hu
    | succ w =>
      have hw' := Nat.le_of_succ_le_succ hw
      have hm := Nat.div_le_self w 2
      have he : lo+w/2+1+(w-w/2) = lo+(w+1) := by
        change Nat.succ (lo+w/2) + (w-w/2) = Nat.succ (lo+w)
        rw [Nat.succ_add, Nat.add_assoc, Nat.add_sub_of_le hm]
      simp only [bisect]
      by_cases h : p (lo+w/2) = true
      · rw [if_pos h]
        exact ih lo (w/2) (hm.trans hw') hl ((hp _).mpr h)
      · rw [if_neg h]
        have hn : lo+w/2+1 ≤ k :=
          Nat.succ_le_of_lt (lt_of_not_ge (mt (hp _).mp h))
        exact ih _ (w-w/2) ((Nat.sub_le _ _).trans hw') hn (hu.trans_eq he.symm)

/-- Least passing time no larger than B. A failed upper endpoint excludes
all earlier times by monotonicity at this cutoff. -/
def search (c X B : ℕ) : Option ℕ :=
  if X = 0 ∨ X < c then some 0
  else if reducedCheck c X B = true then some (bisect (reducedCheck c X) B 0 B)
  else none

private theorem search_at {c X k : ℕ} (h : ∀ t, k ≤ t ↔ check c X t = true) (B : ℕ) :
    search c X B = if k ≤ B then some k else none := by
  have he : reducedCheck c X = check c X := funext (reducedCheck_eq c X)
  unfold search
  rw [reducedCheck_eq c X B, he]
  by_cases h0 : X = 0 ∨ X < c
  · have hz := Nat.eq_zero_of_le_zero ((h 0).mpr ((check_time_zero c X).mpr h0))
    rw [if_pos h0, hz, if_pos (Nat.zero_le B)]
  rw [if_neg h0]
  by_cases hb : k ≤ B
  · rw [if_pos ((h B).mp hb), if_pos hb]
    exact congrArg some (bisect_spec (check c X) k h B 0 B le_rfl (Nat.zero_le _)
      (by simpa only [Nat.zero_add] using hb))
  · have hn : ¬ check c X B = true := fun ht => hb ((h B).mpr ht)
    rw [if_neg hn, if_neg hb]

theorem search_spec {c : ℕ} {σ : ℕ → ℕ} (hσ : First c σ) (X B : ℕ) :
    search c X B = if σ X ≤ B then some (σ X) else none :=
  search_at (hσ.2 X) B

/-- This local statement does not require Counts c or positive density. -/
theorem search_some_iff (c X B k : ℕ) :
    search c X B = some k ↔
      k ≤ B ∧ check c X k = true ∧ ∀ t, check c X t = true → k ≤ t := by
  by_cases hh : ∃ t, check c X t = true
  · let m := Nat.find hh
    have hm : check c X m = true := Nat.find_spec hh
    have hs (t : ℕ) : m ≤ t ↔ check c X t = true :=
      ⟨fun h => check_mono le_rfl h hm, fun h => Nat.find_min' hh h⟩
    rw [search_at hs B]
    constructor
    · intro he
      split at he
      · rename_i hb
        have hk : m = k := Option.some.inj he
        subst k
        exact ⟨hb, hm, fun t ht => (hs t).mpr ht⟩
      · cases he
    · rintro ⟨hb,hk,hmin⟩
      have he : m = k := le_antisymm ((hs k).mpr hk) (hmin m hm)
      rw [he, if_pos hb]
  · have hb : ¬ check c X B = true := fun h => hh ⟨B,h⟩
    have h0 : ¬ (X = 0 ∨ X < c) := fun h => hh ⟨0, (check_time_zero c X).mpr h⟩
    rw [search, if_neg h0, reducedCheck_eq c X B, if_neg hb]
    constructor
    · intro he
      cases he
    · rintro ⟨_,hk,_⟩
      exact False.elim (hh ⟨k,hk⟩)

example : search 2 3 0 = none := by decide
example : search 2 3 8 = some 1 := by decide
example : search 0 0 5 = some 0 := by decide

theorem positive_iff_first :
    CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY ↔
      ∃ c : ℕ, 0 < c ∧ ∃! σ : ℕ → ℕ, First c σ := by
  rw [positive_iff_counts]
  exact exists_congr fun c => and_congr_right fun _ => first_iff c

#print axioms first_iff
#print axioms search_spec
#print axioms search_some_iff
#print axioms positive_iff_first
end CollatzDeltaOne.Positive.Trimmed.PrefixSchedule
