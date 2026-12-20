import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHSplitPNT.Spine.FieldRow
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePrimeTail

/-!
# O02. Difference between the Dedekind Euler logarithm and the split row

An unramified prime of a Galois field with one place of norm p splits
completely. Thus the two rows agree at all primes outside the discriminant.
At higher powers the degree bound suffices for absolute convergence.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open Filter NumberField Ideal IsDedekindDomain WX03.Descent WX03.Cyclotomic
open scoped Classical

variable (K : Type) [Field K] [NumberField K]

def splitRow (n : ℕ) : ℂ :=
  if n.Prime ∧ SplitPNT.splits K n then (Module.finrank ℚ K : ℂ) else 0

theorem splitRow_norm_le (n : ℕ) :
    ‖splitRow K n‖ ≤ (Module.finrank ℚ K : ℝ) := by
  unfold splitRow
  split
  · exact le_of_eq (Complex.norm_natCast _)
  · rw [norm_zero]
    exact Nat.cast_nonneg _

variable [IsGalois ℚ K]

/-- A place at rational norm p has inertia degree one. -/
theorem degree_one_of_atNorm (p : Nat.Primes) (v : WX02.Place K)
    (hv : v ∈ WX01.PlaceLog.atNorm K p.val) : WX03.Pole.degree K p = 1 := by
  let _ : Fact p.val.Prime := ⟨p.property⟩
  have hnorm : Ideal.absNorm v.asIdeal = p.val := WX01.PlaceLog.mem_atNorm.mp hv
  have hi : WX01.PlaceLog.index (v, 0) = p.val ^ 1 := by
    simpa only [WX01.PlaceLog.index, Nat.zero_add, pow_one] using hnorm
  have hb : WX01.PlaceLog.below v = p.val := (WX01.PlaceLog.over_power p.property hi).1
  have hover : v.asIdeal.LiesOver (below p) := by
    unfold below
    rw [← hb]
    exact Int.liesOver_span_absNorm v.asIdeal
  let Q : ↥(Above K p) := ⟨v.asIdeal, v.isPrime, hover⟩
  rw [WX03.Pole.degree, inertiaDegIn_eq_inertiaDeg (below p) Q.val Gal(K/ℚ)]
  apply Nat.pow_right_injective p.property.two_le
  change p.val ^ (Q.val.inertiaDeg ℤ) = p.val ^ 1
  rw [Ideal.pow_inertiaDeg p.val Q.val, pow_one]
  exact hnorm

theorem field_split_at_prime (p : Nat.Primes) (hd : ¬ p.val ∣ (discr K).natAbs) :
    fieldRow K p.val = splitRow K p.val := by
  unfold splitRow
  by_cases hs : Split K p
  · rw [if_pos (show p.val.Prime ∧ SplitPNT.splits K p.val from
      ⟨p.property, p.property, hs⟩)]
    exact (row_split K p).mpr hs
  · have hn : ¬ (p.val.Prime ∧ SplitPNT.splits K p.val) := by
      rintro ⟨_, _, h⟩
      exact hs h
    have he : WX01.PlaceLog.atNorm K p.val = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      exact hs (split_of_degree_one K p hd (degree_one_of_atNorm K p v hv))
    rw [if_neg hn, row_prime K p, primeCount, he, Finset.card_empty, Nat.cast_zero]

/-- Uniform boundedness at higher powers and eventual agreement at primes. -/
theorem field_split_prime_match :
    WX01.PrimeMatch (WX03.Descent.fieldRow K) (splitRow K) 2 := by
  constructor
  · intro n hne
    by_contra hn
    have hnp : ¬ (n.Prime ∧ SplitPNT.splits K n) := by
      intro h
      exact hn ((isPrimePow_nat_iff n).mpr ⟨n, 1, h.1, by decide, pow_one n⟩)
    exact hne (by rw [row_support K hn, splitRow, if_neg hnp])
  · filter_upwards [eventually_gt_atTop (discr K).natAbs] with p hp
    intro hprime m hm hlo
    have hd : ¬ p ∣ (discr K).natAbs := fun h =>
      (not_le_of_gt hp) (Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero K)) h)
    rw [show m = 1 by omega, pow_one]
    exact field_split_at_prime K ⟨p, hprime⟩ hd
  · refine ⟨(Module.finrank ℚ K : ℝ) + (Module.finrank ℚ K : ℝ), by positivity, ?_⟩
    intro p _ m _
    have hrow : ‖fieldRow K (p ^ m)‖ ≤ (Module.finrank ℚ K : ℝ) :=
      WX01.PlaceLog.coeff_le (a := fun _ : WX02.Place K => (1 : ℂ))
        (fun _ => le_of_eq norm_one) (p ^ m)
    exact (norm_sub_le _ _).trans (add_le_add hrow (splitRow_norm_le K _))

end Secondgen.Admission.OddURH.O02Riesz

end
