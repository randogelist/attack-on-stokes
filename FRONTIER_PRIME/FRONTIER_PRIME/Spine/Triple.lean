import FRONTIER_PRIME.Spine.Chains

/-!
# A finite count of two-step descendants

If the multiplier product exceeds B, the ancestor is at most 2X/B.
Its two successors are deterministic, so this part costs at most one
point per ancestor. For the other products we count prime triples.
-/

set_option autoImplicit false

namespace FrontierPrime

open PrimeSeedAdmissibility

def smallAncestorSet (X B : ℕ) : Finset ℕ :=
  (Finset.Icc 3 ((2 * X) / B)).filter Nat.Prime

def smallAncestors (X B : ℕ) : ℕ :=
  (smallAncestorSet X B).card

def multiplierPairs (B : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 2 B).product (Finset.Icc 2 B)).filter fun z =>
    z.1 * z.2 ≤ B ∧ 2 ∣ z.1 ∧ 2 ∣ z.2

theorem mem_multiplierPairs {a b B : ℕ} :
    (a, b) ∈ multiplierPairs B ↔
      (2 ≤ a ∧ a ≤ B) ∧ (2 ≤ b ∧ b ≤ B) ∧ a * b ≤ B ∧ 2 ∣ a ∧ 2 ∣ b := by
  simp only [multiplierPairs, Finset.mem_filter, Finset.product_eq_sprod,
    Finset.mem_product, Finset.mem_Icc, and_assoc]

def tripleSet (X a b : ℕ) : Finset ℕ :=
  (Finset.Icc 3 ((2 * X) / (a * b))).filter fun t =>
    Nat.Prime t ∧ Nat.Prime (a * t + 1) ∧ Nat.Prime (b * (a * t + 1) + 1)

def tripleRow (X a b : ℕ) : ℕ :=
  (tripleSet X a b).card

def tripleCount (X B : ℕ) : ℕ :=
  ∑ z ∈ multiplierPairs B, tripleRow X z.1 z.2

private noncomputable def descendants (s : Finset ℕ) : Finset ℕ :=
  s.image (fun t => primeStep (primeStep t))

private theorem descendants_card (s : Finset ℕ) : (descendants s).card ≤ s.card :=
  Finset.card_image_le

private noncomputable def pairDescendants (X : ℕ) (z : ℕ × ℕ) : Finset ℕ :=
  descendants (tripleSet X z.1 z.2)

open scoped Classical

private theorem deep_cover (X B : ℕ) (hB : 1 ≤ B) :
    (Finset.Ioc X (2 * X)).filter deep ⊆
      descendants (smallAncestorSet X B) ∪ (multiplierPairs B).biUnion (pairDescendants X) := by
  intro q hq
  obtain ⟨hI, hdeep⟩ := Finset.mem_filter.mp hq
  obtain ⟨t, hp, ht, he⟩ := hdeep
  obtain ⟨a, ha, hea, hfirst⟩ := step_form hp ht
  have hp₁ := primeStep_prime hp
  obtain ⟨b, hb, heb, hsecond⟩ := step_form hp₁ (ht.trans (primeStep_gt hp).le)
  have hprod : t * (a * b) ≤ 2 * X := by
    calc
      t * (a * b) = b * (a * t) := by ring
      _ ≤ b * (a * t + 1) := Nat.mul_le_mul_left b (Nat.le_succ _)
      _ ≤ b * (a * t + 1) + 1 := Nat.le_succ _
      _ = q := by rw [← hfirst, ← hsecond, he]
      _ ≤ 2 * X := (Finset.mem_Ioc.mp hI).2
  apply Finset.mem_union.mpr
  by_cases hab : a * b ≤ B
  · right
    have haB : a ≤ B := by
      calc
        a = a * 1 := (Nat.mul_one _).symm
        _ ≤ a * b := Nat.mul_le_mul_left a (by omega)
        _ ≤ B := hab
    have hbB : b ≤ B := by
      calc
        b = 1 * b := (Nat.one_mul _).symm
        _ ≤ a * b := Nat.mul_le_mul_right b (by omega)
        _ ≤ B := hab
    have hpair : (a, b) ∈ multiplierPairs B :=
      mem_multiplierPairs.mpr ⟨⟨ha, haB⟩, ⟨hb, hbB⟩, hab, hea, heb⟩
    have hpos : 0 < a * b := Nat.mul_pos (by omega) (by omega)
    have hp₂ := primeStep_prime hp₁
    rw [hsecond, hfirst] at hp₂
    rw [hfirst] at hp₁
    have hmem : t ∈ tripleSet X a b :=
      Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨ht, (Nat.le_div_iff_mul_le hpos).mpr hprod⟩, hp, hp₁, hp₂⟩
    refine Finset.mem_biUnion.mpr ⟨(a, b), hpair, ?_⟩
    change q ∈ descendants (tripleSet X a b)
    unfold descendants
    exact Finset.mem_image.mpr ⟨t, hmem, he⟩
  · left
    have hsmall : t ≤ (2 * X) / B :=
      (Nat.le_div_iff_mul_le hB).mpr
        ((Nat.mul_le_mul_left t (show B ≤ a * b by omega)).trans hprod)
    have hmem : t ∈ smallAncestorSet X B :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht, hsmall⟩, hp⟩
    unfold descendants
    exact Finset.mem_image.mpr ⟨t, hmem, he⟩

theorem deep_card_le (X B : ℕ) (hB : 1 ≤ B) :
    ((Finset.Ioc X (2 * X)).filter deep).card ≤ smallAncestors X B + tripleCount X B := by
  have rows : ((multiplierPairs B).biUnion (pairDescendants X)).card ≤ tripleCount X B := by
    calc
      _ ≤ ∑ z ∈ multiplierPairs B, (pairDescendants X z).card := by
        apply Finset.card_biUnion_le
      _ ≤ tripleCount X B := by
        unfold tripleCount
        exact Finset.sum_le_sum fun z _ => descendants_card (tripleSet X z.1 z.2)
  exact (Finset.card_le_card (deep_cover X B hB)).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add (descendants_card _) rows))

end FrontierPrime
