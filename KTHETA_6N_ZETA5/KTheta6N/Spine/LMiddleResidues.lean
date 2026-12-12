import KTheta6N.Spine.LMiddle

/-! Candidate discharge of the frozen middle-band modular premise. The
mathematical route uses the canonical least residue, sign symmetry, and the
strict half-range for odd primes. This file has not been compiled or audited.
-/

open Finset
namespace KTheta.Large.MiddleResidues
noncomputable section

/-- Equality to a negative natural residue is detected by a zero remainder. -/
theorem cast_eq_neg_iff_mod (p a c : ℕ) :
    (a : ZMod p) = -(c : ZMod p) ↔ (a+c) % p = 0 := by
  constructor
  · intro h
    have hz : ((a+c : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_add, h, neg_add_cancel]
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff (a+c) p).mp hz)
  · intro h
    have hz : ((a+c : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff (a+c) p).mpr (Nat.dvd_of_mod_eq_zero h)
    have hz' : (a : ZMod p) + (c : ZMod p) = 0 := by
      simpa only [Nat.cast_add] using hz
    have hs := congrArg (fun x : ZMod p => x - (c : ZMod p)) hz'
    simpa using hs

/-- The two signs are distinct for a nonzero strict-half-range representative. -/
theorem sign_distinct (p c : ℕ) (hpodd : 2*(p/2) < p)
    (hc : c ≤ p/2) (hc0 : c ≠ 0) :
    (c : ZMod p) ≠ -(c : ZMod p) := by
  intro he
  have hlt : c+c < p := by omega
  have hz : ((c+c : ℕ) : ZMod p) = 0 := by
    rw [Nat.cast_add]
    have h := congrArg (fun x : ZMod p => x + (c : ZMod p)) he
    simpa only [neg_add_cancel] using h
  have hd : p ∣ c+c := (ZMod.natCast_eq_zero_iff (c+c) p).mp hz
  have hm : (c+c) % p = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.mod_eq_of_lt hlt] at hm
  omega

/-- Actual representatives of odd prime residue classes satisfy both local
sign facts used in the frozen root-count reduction. -/
theorem local_sign_data (p c : ℕ) (hpodd : 2*(p/2) < p)
    (hc : c ≤ p/2) : Middle.LocalSignData p c := by
  unfold Middle.LocalSignData
  constructor
  · intro a
    have hpos : (a : ZMod p) = (c : ZMod p) ↔ a % p = c % p :=
      ZMod.natCast_eq_natCast_iff' a c p
    have hneg := cast_eq_neg_iff_mod p a c
    simpa only [Int.cast_natCast, hpos, hneg]
  · intro hc0 a hboth
    have hp : (a : ZMod p) = (c : ZMod p) := by
      simpa only [Int.cast_natCast] using hboth.1
    have hn : (a : ZMod p) = -(c : ZMod p) := by
      simpa only [Int.cast_natCast] using hboth.2
    exact sign_distinct p c hpodd hc hc0 (hp.symm.trans hn)

/-- Every residue has an admissible representative up to sign. -/
theorem exists_half_representative (p : ℕ) [NeZero p] (z : ZMod p) :
    ∃ c ∈ Finset.range (p/2+1),
      z = ((c : ℤ) : ZMod p) ∨ z = -((c : ℤ) : ZMod p) := by
  have hv : z.val < p := ZMod.val_lt z
  by_cases hs : z.val ≤ p/2
  · refine ⟨z.val, Finset.mem_range.mpr (by omega), Or.inl ?_⟩
    simpa only [Int.cast_natCast] using (ZMod.natCast_zmod_val z).symm
  · refine ⟨p-z.val, Finset.mem_range.mpr (by omega), Or.inr ?_⟩
    have hcast : ((p-z.val : ℕ) : ZMod p) = -z := by
      rw [Nat.cast_sub (Nat.le_of_lt hv)]
      simp only [ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    have hz : z = -((p-z.val : ℕ) : ZMod p) := by
      rw [hcast, neg_neg]
    simpa only [Int.cast_natCast] using hz

/-- Odd primes provide the concrete representative and sign data for every
residue, with no additional mathematical hypothesis. -/
theorem local_representatives (p : ℕ) (hp : p.Prime) (hp2 : 2 < p)
    (z : ZMod p) :
    ∃ c ∈ Finset.range (p/2+1),
      (z = ((c : ℤ) : ZMod p) ∨ z = -((c : ℤ) : ZMod p)) ∧
        Middle.LocalSignData p c := by
  letI : NeZero p := ⟨by omega⟩
  have hmod : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left (by omega)
  have hpodd : 2*(p/2) < p := by omega
  obtain ⟨c, hc, hz⟩ := exists_half_representative p z
  have hcle : c ≤ p/2 := by
    have hlt := Finset.mem_range.mp hc
    omega
  exact ⟨c, hc, hz, local_sign_data p c hpodd hcle⟩

/-- Candidate exact middle-prime coefficient input, with no mathematical
premises. External Lean compilation and axiom audit are still required. -/
theorem middleCoefficients : CustomChain.MiddleCoefficients := by
  apply Middle.middleCoefficients_of_local_sign_data
  intro n p hn hp hs hm z
  exact local_representatives p hp (Middle.middle_prime_gt_two n p hn hs) z

/-- Candidate endpoint with only the three other named inputs retained.
This theorem remains unverified until the matching external audit passes. -/
theorem irrational_of_three_inputs
    (hhigh : CustomChain.HighCoefficients)
    (hconfig : CustomChain.Arch.FrozenConfigurationBound 0 (-Phase3.Arch.capEnergy))
    (hmiddleRate : RateLower CustomPrimeSum.middle (-(86421/50000 : ℝ))) :
    Irrational (riemannZeta (5 : ℂ)).re :=
  TailNext.Assembly.irrational_of_four_inputs middleCoefficients hhigh hconfig hmiddleRate

end
end KTheta.Large.MiddleResidues
