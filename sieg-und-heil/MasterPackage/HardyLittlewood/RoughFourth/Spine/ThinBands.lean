import MasterPackage.HardyLittlewood.RoughFourth.Spine.Support

/-!
# A finite covering of the three exceptional cases in §39.2

The two prime intervals are written as integer inequalities. The proof
uses the full product of the distinct factors only after squarefreeness.
-/

set_option autoImplicit false
open scoped BigOperators

namespace MasterPackage.HardyLittlewood.RoughFourth

def Thin (X m : ℕ) : Prop :=
  ∃ p ∈ m.primeFactors,
    (X < 3 * p ^ 2 ∧ p ^ 2 ≤ 3 * X) ∨ (X < p ^ 4 ∧ p ^ 4 ≤ 81 * X)

private theorem thin_largest_mem {m : ℕ} (hne : m.primeFactors.Nonempty) :
    largest m ∈ m.primeFactors := by
  have hmem := m.primeFactors.max'_mem hne
  have heq : largest m = m.primeFactors.max' hne := by
    unfold largest
    apply le_antisymm
    · apply Finset.sup_le
      intro p hp
      exact m.primeFactors.le_max' p hp
    · exact Finset.le_sup (f := id) hmem
  rw [heq]
  exact hmem

private theorem thin_two {X m : ℕ} (hl : X < m) (hs : Squarefree m)
    (ht : ¬ Thin X m) (hc : m.primeFactors.card = 2) :
    3 * X < (largest m) ^ 2 := by
  have hmem := thin_largest_mem (m := m) (Finset.card_pos.mp (by omega))
  have hprod : m ≤ (largest m) ^ 2 := by
    calc
      m = ∏ p ∈ m.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hs).symm
      _ ≤ ∏ _p ∈ m.primeFactors, largest m :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun _ hp => Finset.le_sup (f := id) hp)
      _ = (largest m) ^ 2 := by rw [Finset.prod_const, hc]
  by_contra! hsmall
  exact ht ⟨largest m, hmem, Or.inl ⟨by omega, hsmall⟩⟩

/-- Without a quarter-power mark, avoiding the second band puts every
factor strictly above three times the quarter power. -/
private theorem thin_large_factors {X m : ℕ} (ht : ¬ Thin X m)
    (hempty : belowQuarter X m.primeFactors = ∅) :
    ∀ p ∈ m.primeFactors, 81 * X < p ^ 4 := by
  intro p hp
  have hgt : X < p ^ 4 := by
    by_contra! hle
    have hmem : p ∈ belowQuarter X m.primeFactors := Finset.mem_filter.mpr ⟨hp, hle⟩
    simp [hempty] at hmem
  by_contra! hle
  exact ht ⟨p, hp, Or.inr ⟨hgt, hle⟩⟩

private theorem thin_product_bound {X : ℕ} (s : Finset ℕ)
    (h : ∀ p ∈ s, 81 * X < p ^ 4) :
    (81 * X) ^ s.card ≤ (∏ p ∈ s, p) ^ 4 := by
  calc
    (81 * X) ^ s.card = ∏ _p ∈ s, 81 * X := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ s, p ^ 4 :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (h p hp).le)
    _ = _ := product_of_powers s 4

private theorem thin_four {X m : ℕ} (hx : 0 < X) (hu : m ≤ 3 * X)
    (hs : Squarefree m) (ht : ¬ Thin X m) (hc : 4 ≤ m.primeFactors.card) :
    (belowQuarter X m.primeFactors).Nonempty := by
  by_contra h
  have hlarge := thin_large_factors ht (Finset.not_nonempty_iff_eq_empty.mp h)
  have hbound : (81 * X) ^ 4 ≤ (3 * X) ^ 4 := by
    calc
      (81 * X) ^ 4 ≤ (81 * X) ^ m.primeFactors.card :=
        Nat.pow_le_pow_right (by positivity) hc
      _ ≤ (∏ p ∈ m.primeFactors, p) ^ 4 := thin_product_bound _ hlarge
      _ = m ^ 4 := by rw [Nat.prod_primeFactors_of_squarefree hs]
      _ ≤ (3 * X) ^ 4 := Nat.pow_le_pow_left hu 4
  nlinarith only [hbound, pow_pos hx 4]

private theorem thin_three {X m : ℕ} (hx : 0 < X) (hu : m ≤ 3 * X)
    (hs : Squarefree m) (ht : ¬ Thin X m) (hc : m.primeFactors.card = 3)
    (hempty : belowQuarter X m.primeFactors = ∅) :
    (largest m) ^ 2 ≤ 3 * X := by
  have hlarge := thin_large_factors ht hempty
  have hmem := thin_largest_mem (m := m) (Finset.card_pos.mp (by omega))
  have hcard : (m.primeFactors.erase (largest m)).card = 2 := by
    simp [Finset.card_erase_of_mem hmem, hc]
  have hrest := thin_product_bound (X := X) (m.primeFactors.erase (largest m))
    (fun p hp => hlarge p (Finset.mem_erase.mp hp).2)
  rw [hcard] at hrest
  by_contra! hbig
  have htop : (3 * X) ^ 2 ≤ (largest m) ^ 4 := by
    calc
      (3 * X) ^ 2 ≤ ((largest m) ^ 2) ^ 2 := Nat.pow_le_pow_left hbig.le 2
      _ = (largest m) ^ 4 := by ring
  have hbound : (3 * X) ^ 2 * (81 * X) ^ 2 ≤ (3 * X) ^ 4 := by
    calc
      (3 * X) ^ 2 * (81 * X) ^ 2 ≤
          (largest m) ^ 4 * (∏ p ∈ m.primeFactors.erase (largest m), p) ^ 4 :=
        Nat.mul_le_mul htop hrest
      _ = (largest m * ∏ p ∈ m.primeFactors.erase (largest m), p) ^ 4 := by rw [mul_pow]
      _ = m ^ 4 := by
        rw [Finset.mul_prod_erase m.primeFactors (fun p => p) hmem,
          Nat.prod_primeFactors_of_squarefree hs]
      _ ≤ (3 * X) ^ 4 := Nat.pow_le_pow_left hu 4
  nlinarith only [hbound, pow_pos hx 4]

/-- Outside the two bands the three remaining conditions of Keep follow
from the size interval and the squarefree factorization. -/
theorem keep_of_no_band {j X m : ℕ} (hX : 4 ≤ X) (hl : X < m) (hu : m ≤ 3 * X)
    (hr : Rough j X m) (hp : ¬ m.Prime) (hs : Squarefree m)
    (hq : X < (m / largest m) ^ 4) (ht : ¬ Thin X m) : Keep j X m := by
  have hx : 0 < X := by omega
  exact ⟨hs, hr, by omega, hp, hq, thin_two hl hs ht, thin_four hx hu hs ht,
    thin_three hx hu hs ht⟩

end MasterPackage.HardyLittlewood.RoughFourth
