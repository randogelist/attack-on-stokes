import URHConditional.Spine.S01.Spine.Full
import Mathlib.NumberTheory.RamificationInertia.Basic
import Mathlib.SetTheory.Cardinal.Finite

set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core.Full

/-- At a prescribed norm q ≥ 2 all contributing primes lie above one
rational prime. They inject into its set of primes upstairs. -/
theorem primePlaces_le_finrank (K : Type) [Field K] [NumberField K]
    (q : ℕ) (hq : 2 ≤ q) : primePlaces K q ≤ Module.finrank ℚ K := by
  classical
  obtain ⟨p, hp, hdq⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  let base : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hb : base ≠ ⊥ := by simpa [base] using hpi.ne_zero
  letI : base.IsMaximal :=
    ((Ideal.span_singleton_prime hpi.ne_zero).mpr hpi).isMaximal hb
  let S := IsDedekindDomain.primesOverFinset base (NumberField.RingOfIntegers K)
  have mem (J : Ideal (NumberField.RingOfIntegers K)) (hj : J.IsPrime)
      (hjq : Ideal.absNorm J = q) : J ∈ S := by
    have hj0 : J ≠ ⊥ := by
      intro he
      rw [he, Ideal.absNorm_bot] at hjq
      omega
    have hd : p ∣ Ideal.absNorm J := by rw [hjq]; exact hdq
    obtain ⟨P, hm, hu, hd'⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp J hd
    have he : J = P := (hj.isMaximal hj0).eq_of_le hm.ne_top (Ideal.le_of_dvd hd')
    have ho : J.LiesOver base := by
      refine ⟨?_⟩
      rw [he]
      exact hu.symm
    exact (IsDedekindDomain.mem_primesOverFinset_iff hb (NumberField.RingOfIntegers K)).mpr
      ⟨hj, ho⟩
  let X := {J : Ideal (NumberField.RingOfIntegers K) // J.IsPrime ∧ Ideal.absNorm J = q}
  let f : X → ↥S := fun J => ⟨J.val, mem J.val J.property.1 J.property.2⟩
  have inj : Function.Injective f := by
    intro I J h
    exact Subtype.ext (congrArg (fun a : ↥S => a.val) h)
  calc
    primePlaces K q = Nat.card X := rfl
    _ ≤ Nat.card ↥S := Nat.card_le_card_of_injective f inj
    _ = S.card := Nat.card_eq_finsetCard S
    _ ≤ Module.finrank ℚ K :=
      Ideal.card_primesOverFinset_le_finrank (NumberField.RingOfIntegers K) ℚ K hb

end URHConditional.S01Core.Full
end

#print axioms URHConditional.S01Core.Full.primePlaces_le_finrank
