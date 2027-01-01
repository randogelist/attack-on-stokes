/- Adapted from Level.Descent.Coupling.Bins by Rahil Banthia, under Apache-2.0.
   Module path and local import prefix changed for isolated use. See vendor/NOTICE. -/
module

public import FrozenDescent.Coupling.Parameters

/-!
# Many particles with a nearby partner

The mass pays for the particles above the square-root threshold.
In each remaining occupied level bin we reserve a single representative.
Every other particle in the bin can then merge with a particle outside
the set of candidates.
-/

@[expose] public section

namespace Fuse.Linear

open Finset

private lemma value_le {x : ℝ} {p : Pt} {a : ℕ}
    (h : Real.sqrt (v x p) ≤ 2 ^ a) : v x p ≤ 2 ^ (2 * a) := by
  rw [Nat.mul_comm 2 a, pow_mul]
  exact (Real.sqrt_le_iff.mp h).2

private lemma large_charge {A S : SetP} {x : ℝ} {L a : ℕ}
    (hm : mass A x ≤ 2 ^ 50 * L)
    (h : ∀ p ∈ A \ S, 2 ^ a ≤ Real.sqrt (v x p)) :
    (A \ S).card * a ≤ 2 ^ 50 * L := by
  have ha : (a : ℝ) ≤ 2 ^ a := by
    exact_mod_cast (Nat.lt_two_pow_self : a < 2 ^ a).le
  have hbound : ((A \ S).card : ℝ) * a ≤ 2 ^ 50 * L := by
    calc
      _ = ∑ _p ∈ A \ S, (a : ℝ) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ A \ S, Real.sqrt (v x p) :=
        sum_le_sum fun p hp => ha.trans (h p hp)
      _ ≤ mass A x := sum_le_sum_of_subset_of_nonneg sdiff_subset
        (fun p _ _ => Real.sqrt_nonneg (v x p))
      _ ≤ _ := hm
  exact_mod_cast hbound

private lemma representatives (S : SetP) (f : Pt → ℕ) :
    ∃ R : SetP, R.card ≤ (S.image f).card ∧
      ∀ p ∈ S, ∃ q ∈ R, q ∈ S ∧ f p = f q := by
  classical
  have hex : ∀ i : ℕ, ∃ q : Pt, i ∈ S.image f → q ∈ S ∧ f q = i := by
    intro i
    by_cases hi : i ∈ S.image f
    · obtain ⟨q, hq, hfi⟩ := mem_image.mp hi
      exact ⟨q, fun _ => ⟨hq, hfi⟩⟩
    · exact ⟨(0, 0), fun h => (hi h).elim⟩
  let rep : ℕ → Pt := fun i => Classical.choose (hex i)
  refine ⟨(S.image f).image rep, card_image_le, ?_⟩
  intro p hp
  have hi : f p ∈ S.image f := mem_image_of_mem _ hp
  obtain ⟨hq, hf⟩ := Classical.choose_spec (hex (f p)) hi
  exact ⟨rep (f p), mem_image_of_mem _ hi, hq, hf.symm⟩

/-- The selected set omits the reserved representative of every occupied
bin. Each of its particles has an admissible partner among the reserves. -/
theorem bins {L a : ℕ} (s : Scale L a) (pair : PairBound) {A : SetP} {x : ℝ}
    (hv : Valid A x) (hl : Levels A (512 * L)) (hm : mass A x ≤ 2 ^ 50 * L)
    (hc : 2 ^ 52 * L < A.card * a) :
    ∃ U : SetP, U ⊆ A ∧ 2 ^ 51 * L ≤ U.card * a ∧
      ∀ p ∈ U, ∃ q ∈ A, q ∉ U ∧ Can a p q := by
  classical
  let S := A.filter fun p => Real.sqrt (v x p) ≤ 2 ^ a
  have hSA : S ⊆ A := filter_subset _ _
  have hlarge : (A \ S).card * a ≤ 2 ^ 50 * L := by
    apply large_charge hm
    intro p hp
    obtain ⟨hpA, hpS⟩ := mem_sdiff.mp hp
    exact le_of_not_ge fun h => hpS (mem_filter.mpr ⟨hpA, h⟩)
  let f : Pt → ℕ := fun p => p.1 / a
  obtain ⟨R, hR, hrep⟩ := representatives S f
  have hbins : (S.image f).card ≤ 512 * L / a + 1 := by
    rw [← card_range (512 * L / a + 1)]
    apply card_le_card
    intro i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hl p (hSA hp))))
  have hreserve : R.card * a ≤ 513 * L := by
    refine (Nat.mul_le_mul_right a (hR.trans hbins)).trans ?_
    rw [Nat.add_mul, one_mul]
    have := Nat.div_mul_le_self (512 * L) a
    have ha := s.le
    omega
  refine ⟨S \ R, sdiff_subset.trans hSA, ?_, ?_⟩
  · have hkeep : S.card ≤ (S \ R).card + R.card := card_le_card_sdiff_add_card
    have hmul := Nat.mul_le_mul_right a hkeep
    rw [Nat.add_mul] at hmul
    rw [← card_sdiff_add_card_eq_card hSA, Nat.add_mul] at hc
    norm_num at hc hlarge ⊢
    omega
  · intro p hp
    have hpS := (mem_sdiff.mp hp).1
    obtain ⟨q, hqR, hqS, heq⟩ := hrep p hpS
    refine ⟨q, hSA hqS, fun hq => (mem_sdiff.mp hq).2 hqR, ?_⟩
    exact pair s.one (x := x) (p := p) (q := q) heq
      (hv p (hSA hpS)) (value_le (mem_filter.mp hpS).2)
      (hv q (hSA hqS)) (value_le (mem_filter.mp hqS).2)

end Fuse.Linear

end
