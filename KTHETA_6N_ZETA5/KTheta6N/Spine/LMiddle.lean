import KTheta6N.Spine.AMiddle
import KTheta6N.Spine.P10Middle
import KTheta6N.Spine.TAssemble

/-!
A candidate reduction of the middle-prime obligation to finite residue
counting. No counting fact below is assumed silently: `ResidueCountData`
records the two still-missing identities and the representative existence.
This module has not been checked by Lean in the present environment.
-/

open Finset
open scoped BigOperators
open Filter
noncomputable section
namespace KTheta.Large.Middle

def dcount (n p : ℕ) (z : ZMod p) : ℕ :=
  ((Phase9Middle.DRoots n).filter fun γ : ℤ => (γ : ZMod p) = z).card

def ecount (n p : ℕ) (a b : Fin (6*n)) (z : ZMod p) : ℕ :=
  ((Phase9Middle.entryRoots n p a b).filter fun γ : ℤ => (γ : ZMod p) = z).card

/-- Five copies of the D roots are present, regardless of row roots. -/
theorem entry_ge_five_den (n p : ℕ) (a b : Fin (6*n)) (z : ZMod p) :
    5 * dcount n p z ≤ ecount n p a b z := by
  have h := Advance.Middle.entryRoots_filter_card_explicit n p a b z
  dsimp [ecount, dcount] at *
  omega

/-- The selected representative contributes both frozen row multiplicities. -/
theorem entry_ge_class (n p c : ℕ) (a b : Fin (6*n))
    (hc : c ∈ Finset.range (p/2+1)) :
    5 * dcount n p ((c : ℤ) : ZMod p) +
      Phase5Middle.frozenCounts n p a.val c +
      Phase5Middle.frozenCounts n p b.val c ≤
      ecount n p a b ((c : ℤ) : ZMod p) := by
  exact Advance.Middle.entryRoots_class_lower n p c a b hc

/-- The identities here concern only the original denominator roots and
signed pole set; they do not quantify over matrix rows or their counts.
They are not proved by this module. -/
def ResidueCountData (n p : ℕ) : Prop :=
  ∀ z : ZMod p, ∃ c ∈ Finset.range (p/2+1),
    (z = ((c : ℤ) : ZMod p) ∨ z = -((c : ℤ) : ZMod p)) ∧
    dcount n p ((c : ℤ) : ZMod p) + dcount n p (-((c : ℤ) : ZMod p)) =
      (if c = 0 then 2 else 1) * Normalization.Profile.classCount n p c ∧
    (Apery.plc p (Apery.PlK (8*n)) ((c : ℤ) : ZMod p)).card =
      (if c = 0 then 2 else 1) * Normalization.Profile.classCount (8*n) p c

/-- A representative and the two finite denominator counts give the exact
class lower bound required for the concrete entry roots. -/
theorem class_root_lower_at_rep (n p c : ℕ) (a b : Fin (6*n))
    (hc : c ∈ Finset.range (p/2+1))
    (hd : dcount n p ((c : ℤ) : ZMod p) + dcount n p (-((c : ℤ) : ZMod p)) =
      (if c = 0 then 2 else 1) * Normalization.Profile.classCount n p c)
    (hp : (Apery.plc p (Apery.PlK (8*n)) ((c : ℤ) : ZMod p)).card =
      (if c = 0 then 2 else 1) * Normalization.Profile.classCount (8*n) p c) :
    (if c = 0 then (2 : ℚ) else 1) *
      ((Normalization.Profile.alpha n p c : ℚ) +
        (Phase5Middle.frozenCounts n p a.val c : ℚ) +
        (Phase5Middle.frozenCounts n p b.val c : ℚ)) ≤
    ((if ((c : ℤ) : ZMod p) = 0 then 5 else 0) +
      ecount n p a b ((c : ℤ) : ZMod p) +
      ecount n p a b (-((c : ℤ) : ZMod p)) : ℕ) -
      (Apery.plc p (Apery.PlK (8*n)) ((c : ℤ) : ZMod p)).card := by
  have hpos := entry_ge_class n p c a b hc
  have hneg := entry_ge_five_den n p a b (-((c : ℤ) : ZMod p))
  by_cases hz : c = 0
  · subst c
    simp only [if_pos rfl] at hd hp ⊢
    simp only [Nat.cast_zero, Int.cast_zero, neg_zero] at hd hp hpos hneg ⊢
    have hposQ : (5 : ℚ) * dcount n p 0 +
        Phase5Middle.frozenCounts n p a.val 0 + Phase5Middle.frozenCounts n p b.val 0 ≤
        ecount n p a b 0 := by exact_mod_cast hpos
    have hdQ : (dcount n p 0 : ℚ) + dcount n p 0 =
        2 * (Normalization.Profile.classCount n p 0 : ℚ) := by exact_mod_cast hd
    have hpQ : ((Apery.plc p (Apery.PlK (8*n)) 0).card : ℚ) =
        2 * (Normalization.Profile.classCount (8*n) p 0 : ℚ) := by exact_mod_cast hp
    simp only [Normalization.Profile.alpha, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat,
      Nat.cast_zero, if_pos rfl] at *
    norm_num1 at *
    simp only [if_true] at *
    linarith
  · simp only [if_neg hz, one_mul] at hd hp ⊢
    have hposQ : (5 : ℚ) * dcount n p ((c : ℤ) : ZMod p) +
        Phase5Middle.frozenCounts n p a.val c + Phase5Middle.frozenCounts n p b.val c ≤
        ecount n p a b ((c : ℤ) : ZMod p) := by exact_mod_cast hpos
    have hnegQ : (5 : ℚ) * dcount n p (-((c : ℤ) : ZMod p)) ≤
        ecount n p a b (-((c : ℤ) : ZMod p)) := by exact_mod_cast hneg
    have hdQ : (dcount n p ((c : ℤ) : ZMod p) : ℚ) +
        dcount n p (-((c : ℤ) : ZMod p)) =
        Normalization.Profile.classCount n p c := by exact_mod_cast hd
    have hpQ : ((Apery.plc p (Apery.PlK (8*n)) ((c : ℤ) : ZMod p)).card : ℚ) =
        Normalization.Profile.classCount (8*n) p c := by exact_mod_cast hp
    have hi : (0 : ℚ) ≤ (if ((c : ℤ) : ZMod p) = 0 then (5 : ℚ) else 0) := by
      split_ifs <;> norm_num
    simp only [Normalization.Profile.alpha, Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_mul,
      Int.cast_ofNat, Int.cast_natCast, Nat.cast_add, Nat.cast_ite, Nat.cast_ofNat,
      Nat.cast_zero] at *
    norm_num1 at *
    linarith

/-- Signed poles are exactly the positive and negative denominator root
counts, for every modulus, including the zero residue. -/
theorem pole_count_eq_pair (m p : ℕ) (z : ZMod p) :
    (Apery.plc p (Apery.PlK m) z).card = dcount m p z + dcount m p (-z) := by
  classical
  have h : (Apery.plc p (Apery.PlK m) z).card =
      ∑ r ∈ Apery.PlK m, if (r : ZMod p) = z then (1 : ℕ) else 0 := by
    simp [Apery.plc]
  rw [h, Apery.sum_PlK, Finset.sum_add_distrib]
  simp only [dcount, Advance.Middle.DRoots_filter_card, Int.cast_neg,
    neg_eq_iff_eq_neg]

/-- The signed pole count is invariant under negating the residue. -/
theorem pole_count_neg (n p : ℕ) (z : ZMod p) :
    (Apery.plc p (Apery.PlK (8*n)) (-z)).card =
      (Apery.plc p (Apery.PlK (8*n)) z).card := by
  rw [pole_count_eq_pair, pole_count_eq_pair]
  simp only [neg_neg, add_comm]

/-- The only local modular facts needed to derive the finite count formula.
The disjointness requirement is restricted to nonzero representatives; it
is valid for odd primes but can fail at the self-opposite class modulo two. -/
def LocalSignData (p c : ℕ) : Prop :=
  (∀ a : ℕ,
    (((a : ℤ) : ZMod p) = ((c : ℤ) : ZMod p) ∨
      ((a : ℤ) : ZMod p) = -((c : ℤ) : ZMod p)) ↔
      a % p = c % p ∨ (a+c) % p = 0) ∧
  (c ≠ 0 → ∀ a : ℕ,
    ¬ (((a : ℤ) : ZMod p) = ((c : ℤ) : ZMod p) ∧
       ((a : ℤ) : ZMod p) = -((c : ℤ) : ZMod p)))

/-- The modular statement above implies the exact finite multiplicity
identity uniformly for every truncation length. -/
theorem denominator_pair_of_local_sign_data (m p c : ℕ)
    (h : LocalSignData p c) :
    dcount m p ((c : ℤ) : ZMod p) + dcount m p (-((c : ℤ) : ZMod p)) =
      (if c = 0 then 2 else 1) * Normalization.Profile.classCount m p c := by
  classical
  have hcard : Normalization.Profile.classCount m p c =
      ∑ a ∈ Finset.Icc 1 m, if a % p = c % p ∨ (a+c) % p = 0 then (1 : ℕ) else 0 := by
    simp [Normalization.Profile.classCount]
  rw [hcard]
  simp only [dcount, Advance.Middle.DRoots_filter_card, ← Finset.sum_add_distrib]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hz : c = 0
  · subst c
    have hiff := h.1 a
    simp only [Nat.cast_zero, Int.cast_zero, neg_zero, if_pos rfl,
      Int.cast_natCast, Nat.zero_mod, Nat.add_zero] at hiff ⊢
    by_cases hzero : (a : ZMod p) = 0
    · have hp : a % p = 0 := by
        have hp' := hiff.mp (Or.inl hzero)
        simpa only [or_self] using hp'
      simp [hzero, hp]
    · have hp : ¬(a % p = 0) := by
        intro hp
        rcases hiff.mpr (Or.inl hp) with hv | hv <;> exact hzero hv
      simp [hzero, hp]
  · simp only [if_neg hz, one_mul]
    have hiff := h.1 a
    have hdisjoint := h.2 hz a
    simp only [Int.cast_natCast] at hiff hdisjoint ⊢
    by_cases hpos : (a : ZMod p) = (c : ZMod p)
    · have hneg : ¬ ((a : ZMod p) = -(c : ZMod p)) := by
        intro hn
        exact hdisjoint ⟨hpos, hn⟩
      have hp := hiff.mp (Or.inl hpos)
      have hcneg : (c : ZMod p) ≠ -(c : ZMod p) := by
        intro he
        exact hneg (hpos.trans he)
      simp [hpos, hneg, hp, hcneg]
    · by_cases hneg : (a : ZMod p) = -(c : ZMod p)
      · have hp := hiff.mp (Or.inr hneg)
        have hcpos : -(c : ZMod p) ≠ (c : ZMod p) := by
          intro he
          exact hpos (hneg.trans he)
        simp [hpos, hneg, hp, hcpos]
      · have hp : ¬(a % p = c % p ∨ (a+c) % p = 0) := by
          intro hp
          rcases hiff.mpr hp with hv | hv
          · exact hpos hv
          · exact hneg hv
        simp [hpos, hneg, hp]

/-- The pole-count identity above removes one independent counting problem:
only the same signed-D-root formula at n and 8n and the existence of a
representative remain. -/
def DenominatorCountData (n p : ℕ) : Prop :=
  ∀ z : ZMod p, ∃ c ∈ Finset.range (p/2+1),
    (z = ((c : ℤ) : ZMod p) ∨ z = -((c : ℤ) : ZMod p)) ∧
    (∀ m ∈ ({n, 8*n} : Finset ℕ),
      dcount m p ((c : ℤ) : ZMod p) + dcount m p (-((c : ℤ) : ZMod p)) =
        (if c = 0 then 2 else 1) * Normalization.Profile.classCount m p c)

theorem residue_data_of_denominator_data (n p : ℕ)
    (h : DenominatorCountData n p) : ResidueCountData n p := by
  intro z
  obtain ⟨c, hc, hz, hcounts⟩ := h z
  refine ⟨c, hc, hz, hcounts n (by simp), ?_⟩
  rw [pole_count_eq_pair]
  exact hcounts (8*n) (by simp)

/-- A representative carrying the local modular facts suffices for both
finite truncations, and thereby all frozen matrix entries. -/
theorem denominator_data_of_local_sign_data (n p : ℕ)
    (hrep : ∀ z : ZMod p, ∃ c ∈ Finset.range (p/2+1),
      (z = ((c : ℤ) : ZMod p) ∨ z = -((c : ℤ) : ZMod p)) ∧ LocalSignData p c) :
    DenominatorCountData n p := by
  intro z
  obtain ⟨c, hc, hz, hlocal⟩ := hrep z
  exact ⟨c, hc, hz, fun m _ => denominator_pair_of_local_sign_data m p c hlocal⟩

/-- Given the finite count data, every frozen entry satisfies the existing
class-budget input. -/
theorem class_root_lower_of_counts (n p : ℕ) (hcount : ResidueCountData n p) :
    Phase10Middle.ClassRootLowerBound n p := by
  intro a b z
  obtain ⟨c, hc, hz, hd, hp⟩ := hcount z
  refine ⟨c, hc, ?_⟩
  have h := class_root_lower_at_rep n p c a b hc hd hp
  rcases hz with hz | hz
  · subst z
    simpa only [ecount] using h
  · subst z
    have hsym := pole_count_neg n p ((c : ℤ) : ZMod p)
    simp only [neg_neg, neg_eq_zero, hsym, ecount] 
    simpa only [ecount, add_comm, add_left_comm, add_assoc] using h

theorem middleCoefficients_of_residue_counts
    (hcount : ∀ n p : ℕ, Normalization.Profile.localThreshold ≤ n →
      p.Prime → n < 108*p → p ≤ 3*n → ResidueCountData n p) :
    CustomChain.MiddleCoefficients := by
  apply Phase10Middle.middleCoefficients_of_class_root_lower
  intro n p hn hp hs hm
  exact class_root_lower_of_counts n p (hcount n p hn hp hs hm)

theorem middleCoefficients_of_denominator_counts
    (hcount : ∀ n p : ℕ, Normalization.Profile.localThreshold ≤ n →
      p.Prime → n < 108*p → p ≤ 3*n → DenominatorCountData n p) :
    CustomChain.MiddleCoefficients := by
  apply middleCoefficients_of_residue_counts
  intro n p hn hp hs hm
  exact residue_data_of_denominator_data n p (hcount n p hn hp hs hm)

/-- The actual eventual middle band excludes the exceptional prime two. -/
theorem middle_prime_gt_two (n p : ℕ)
    (hn : Normalization.Profile.localThreshold ≤ n) (hs : n < 108*p) : 2 < p := by
  unfold Normalization.Profile.localThreshold at hn
  omega

/-- Remaining finite modular representatives and sign facts, when established
in the actual middle-prime range, imply the coefficient obligation. -/
theorem middleCoefficients_of_local_sign_data
    (hrep : ∀ n p : ℕ, Normalization.Profile.localThreshold ≤ n →
      p.Prime → n < 108*p → p ≤ 3*n →
      ∀ z : ZMod p, ∃ c ∈ Finset.range (p/2+1),
        (z = ((c : ℤ) : ZMod p) ∨ z = -((c : ℤ) : ZMod p)) ∧ LocalSignData p c) :
    CustomChain.MiddleCoefficients := by
  apply middleCoefficients_of_denominator_counts
  intro n p hn hp hs hm
  exact denominator_data_of_local_sign_data n p (hrep n p hn hp hs hm)

/-- Candidate end-to-end assembly. The elementary local sign premise and
three other mathematical inputs remain explicit. -/
theorem irrational_of_local_sign_and_three_inputs
    (hrep : ∀ n p : ℕ, Normalization.Profile.localThreshold ≤ n →
      p.Prime → n < 108*p → p ≤ 3*n →
      ∀ z : ZMod p, ∃ c ∈ Finset.range (p/2+1),
        (z = ((c : ℤ) : ZMod p) ∨ z = -((c : ℤ) : ZMod p)) ∧ LocalSignData p c)
    (hhigh : CustomChain.HighCoefficients)
    (hconfig : CustomChain.Arch.FrozenConfigurationBound 0 (-Phase3.Arch.capEnergy))
    (hmiddleRate : RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  TailNext.Assembly.irrational_of_four_inputs
    (middleCoefficients_of_local_sign_data hrep) hhigh hconfig hmiddleRate

end KTheta.Large.Middle
end
