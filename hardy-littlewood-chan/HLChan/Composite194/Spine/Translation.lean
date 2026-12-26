import HLChan.Spine.ChanDischarge

/-!
Translation in the original zero-based Chan convention. The residue
bijection works for every positive modulus. Equality of singular series
uses equality of the factors, with no convergence assumption.
-/

set_option autoImplicit false
noncomputable section

open MasterPackage.ChallengerDefinitions
open scoped Classical BigOperators Topology

namespace MasterPackage.HardyLittlewood.Composite194

def shift (x : ℕ) (s : Finset ℕ) : Finset ℕ :=
  s.image (fun i => x + i)

private theorem add_injective (x : ℕ) : Function.Injective (fun i : ℕ => x + i) :=
  fun _ _ h => Nat.add_left_cancel h

theorem shift_card (x : ℕ) (s : Finset ℕ) : (shift x s).card = s.card :=
  Finset.card_image_of_injective s (add_injective x)

theorem shift_injective (x : ℕ) : Function.Injective (shift x) := by
  intro s t he
  ext i
  have hm (u : Finset ℕ) : x + i ∈ shift x u ↔ i ∈ u := by
    unfold shift
    constructor
    · intro hi
      obtain ⟨j, hj, hj'⟩ := Finset.mem_image.mp hi
      exact Nat.add_left_cancel hj' ▸ hj
    · intro hi
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  rw [← hm s, he, hm t]

theorem shift_subset_range (x : ℕ) {B : ℕ} {s : Finset ℕ}
    (hs : s ⊆ Finset.range B) : shift x s ⊆ Finset.range (x + B) := by
  intro j hj
  unfold shift at hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  have hlt := Finset.mem_range.mp (hs hi)
  apply Finset.mem_range.mpr
  omega

private theorem form_injective :
    Function.Injective (fun i : ℕ => (⟨1, i⟩ : AffineForm)) :=
  fun _ _ h => congrArg AffineForm.intercept h

private theorem form_count (s : Finset ℕ) :
    (ShiftPattern.mk s).toAffineSystem.forms.card = s.card :=
  Finset.card_image_of_injective s form_injective

private def bad (s : Finset ℕ) (p : ℕ) : Finset ℕ :=
  (Finset.range p).filter (fun r =>
    ∃ L ∈ (ShiftPattern.mk s).toAffineSystem.forms, L.eval r % p = 0)

private theorem mem_bad (s : Finset ℕ) (p r : ℕ) :
    r ∈ bad s p ↔ r < p ∧ ∃ i ∈ s, (r + i) % p = 0 := by
  rw [bad, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hr, L, hL, h0⟩
    change L ∈ s.image (fun i => (⟨1, i⟩ : AffineForm)) at hL
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hL
    exact ⟨hr, i, hi, by simpa only [AffineForm.eval, one_mul] using h0⟩
  · rintro ⟨hr, i, hi, h0⟩
    refine ⟨hr, ⟨1, i⟩, ?_, ?_⟩
    · change (⟨1, i⟩ : AffineForm) ∈ s.image (fun j => (⟨1, j⟩ : AffineForm))
      exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
    · simpa only [AffineForm.eval, one_mul] using h0

private theorem bad_shift_iff (x : ℕ) (s : Finset ℕ) {p r : ℕ} (hr : r < p) :
    r ∈ bad (shift x s) p ↔ (x + r) % p ∈ bad s p := by
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le r) hr
  have hmod (i : ℕ) : ((x + r) % p + i) % p = (r + (x + i)) % p := by
    rw [Nat.mod_add_mod, Nat.add_comm x r, Nat.add_assoc]
  rw [mem_bad, mem_bad]
  unfold shift
  constructor
  · rintro ⟨_, j, hj, hz⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact ⟨Nat.mod_lt _ hp, i, hi, (hmod i).trans hz⟩
  · rintro ⟨_, i, hi, hz⟩
    exact ⟨hr, x + i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, (hmod i).symm.trans hz⟩

/-- Adding x permutes the forbidden residues. -/
theorem localRootCount_shift (x : ℕ) (s : Finset ℕ) {p : ℕ} (hp : 0 < p) :
    (ShiftPattern.mk (shift x s)).toAffineSystem.localRootCount p =
      (ShiftPattern.mk s).toAffineSystem.localRootCount p := by
  change (bad (shift x s) p).card = (bad s p).card
  refine Finset.card_bij (fun r _ => (x + r) % p) ?_ ?_ ?_
  · intro r hr
    exact (bad_shift_iff x s ((mem_bad _ _ _).mp hr).1).mp hr
  · intro r hr u hu h
    have hc := Nat.ModEq.add_left_cancel' x (show Nat.ModEq p (x + r) (x + u) from h)
    change r % p = u % p at hc
    rwa [Nat.mod_eq_of_lt ((mem_bad _ _ _).mp hr).1,
      Nat.mod_eq_of_lt ((mem_bad _ _ _).mp hu).1] at hc
  · intro b hb
    have hb' := ((mem_bad _ _ _).mp hb).1
    let r := (p - x % p + b) % p
    have hr : r < p := Nat.mod_lt _ hp
    have he : (x + r) % p = b := by
      dsimp [r]
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod x (p - x % p + b) p, ← Nat.add_assoc,
        Nat.add_comm (x % p) (p - x % p), Nat.sub_add_cancel (Nat.mod_lt x hp).le,
        ← Nat.mod_add_mod p b p, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hb']
    refine ⟨r, (bad_shift_iff x s hr).mpr ?_, he⟩
    rwa [he]

theorem singularFactor_shift (x : ℕ) (s : Finset ℕ) (p : ℕ) :
    (ShiftPattern.mk (shift x s)).toAffineSystem.singularFactor p =
      (ShiftPattern.mk s).toAffineSystem.singularFactor p := by
  by_cases hp : p.Prime
  · simp only [FiniteAffineSystem.singularFactor, if_pos hp,
      localRootCount_shift x s hp.pos, form_count, shift_card]
  · simp only [FiniteAffineSystem.singularFactor, if_neg hp]

theorem singularSeries_shift (x : ℕ) (s : Finset ℕ) :
    (ShiftPattern.mk (shift x s)).singularSeries = (ShiftPattern.mk s).singularSeries := by
  have h : (ShiftPattern.mk (shift x s)).toAffineSystem.singularFactor =
      (ShiftPattern.mk s).toAffineSystem.singularFactor :=
    funext (singularFactor_shift x s)
  change (∏' p : ℕ, (ShiftPattern.mk (shift x s)).toAffineSystem.singularFactor p) =
    ∏' p : ℕ, (ShiftPattern.mk s).toAffineSystem.singularFactor p
  rw [h]

theorem mangoldt_forms (s : Finset ℕ) (n : ℕ) :
    (ShiftPattern.mk s).toAffineSystem.mangoldtProduct n =
      ∏ i ∈ s, ArithmeticFunction.vonMangoldt (n + i) := by
  change (∏ L ∈ s.image (fun i => (⟨1, i⟩ : AffineForm)),
    ArithmeticFunction.vonMangoldt (L.eval n)) = _
  rw [Finset.prod_image form_injective.injOn]
  simp only [AffineForm.eval, one_mul]

theorem mangoldtProduct_shift (x : ℕ) (s : Finset ℕ) (n : ℕ) :
    (ShiftPattern.mk (shift x s)).toAffineSystem.mangoldtProduct n =
      (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (x + n) := by
  rw [mangoldt_forms, mangoldt_forms, shift, Finset.prod_image (add_injective x).injOn]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [← Nat.add_assoc, Nat.add_comm n x]

private theorem chan_range (s : Finset ℕ) (x : ℕ) :
    chanError ⟨s⟩ x =
      (∑ n ∈ Finset.range x, (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (n + 1 + 1)) -
        (x : ℝ) * (ShiftPattern.mk s).singularSeries := by
  have he : Finset.Icc 1 x = Finset.Ico 1 (x + 1) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  unfold chanError
  rw [he, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  refine congrArg (fun z : ℝ => z - (x : ℝ) * (ShiftPattern.mk s).singularSeries) ?_
  refine Finset.sum_congr rfl ?_
  intro n _
  rw [Nat.add_comm 1 n]

/-- Subtract the translated tail of the correlation at length x+y. -/
theorem chan_translate (x y : ℕ) (s : Finset ℕ) :
    chanError ⟨s⟩ x = chanError ⟨s⟩ (x + y) - chanError ⟨shift x s⟩ y := by
  have htail :
      (∑ n ∈ Finset.range y,
          (ShiftPattern.mk s).toAffineSystem.mangoldtProduct (x + n + 1 + 1)) =
        ∑ n ∈ Finset.range y,
          (ShiftPattern.mk (shift x s)).toAffineSystem.mangoldtProduct (n + 1 + 1) := by
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [mangoldtProduct_shift, show x + n + 1 + 1 = x + (n + 1 + 1) by omega]
  rw [chan_range s x, chan_range s (x + y), chan_range (shift x s) y,
    Finset.sum_range_add, htail, singularSeries_shift, Nat.cast_add]
  ring

end MasterPackage.HardyLittlewood.Composite194
