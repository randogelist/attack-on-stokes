import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Recognition
import Mathlib.Data.Nat.Prime.Infinite

/-!
# WX-03. Distinguishing cyclotomic fields while retaining zeros

A multiple of a level preserves the zeros of its cyclotomic product.
For countably many prescribed levels choose multiples of distinct
degrees. All separation is on the strip, with no change at the pole.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Cyclotomic

open DirichletCharacter

variable {m n : ℕ} [NeZero m] [NeZero n]

theorem contains_zero (hd : m ∣ n) (χ : DirichletCharacter ℂ m) {s : ℂ}
    (hz : (factor χ).value s = 0) : total n s = 0 := by
  unfold total
  refine Finset.prod_eq_zero (Finset.mem_univ (changeLevel hd χ)) ?_
  rw [factor_raise hd χ]
  exact hz

theorem multiple_zero (hd : m ∣ n) {s : ℂ} (hz : total m s = 0) : total n s = 0 := by
  unfold total at hz
  obtain ⟨χ, _, hχ⟩ := Finset.prod_eq_zero_iff.mp hz
  exact contains_zero hd χ hχ

private theorem larger (n : ℕ) (hn : NeZero n) (b : ℕ) :
    ∃ a : ℕ, NeZero a ∧ n ∣ a ∧ b < a.totient := by
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (b + 2)
  have ha := mul_ne_zero hn.out hprime.ne_zero
  refine ⟨n * p, ⟨ha⟩, dvd_mul_right _ _, ?_⟩
  have hd : p.totient ∣ (n * p).totient := Nat.totient_dvd_of_dvd (dvd_mul_left _ _)
  refine lt_of_lt_of_le ?_ (Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha)) hd)
  rw [Nat.totient_prime hprime]
  omega

private def increasing (b : ℕ → ℕ) (hb : ∀ i, NeZero (b i)) : ℕ → ℕ
  | 0 => (larger (b 0) (hb 0) 0).choose
  | k + 1 => (larger (b (k + 1)) (hb (k + 1)) (increasing b hb k).totient).choose

theorem distinct_levels {I : Type} [Countable I] (b : I → ℕ) (hb : ∀ i, NeZero (b i)) :
    ∃ a : I → ℕ, (∀ i, NeZero (a i)) ∧ (∀ i, b i ∣ a i) ∧
      Function.Injective (fun i => (a i).totient) := by
  cases isEmpty_or_nonempty I with
  | inl he =>
    refine ⟨b, hb, fun _ => dvd_refl _, ?_⟩
    intro i
    exact isEmptyElim i
  | inr he =>
    obtain ⟨u, hu⟩ := exists_surjective_nat I
    let c := fun j => b (u j)
    let hc := fun j => hb (u j)
    let a := increasing c hc
    have hs : StrictMono (fun k => (a k).totient) :=
      strictMono_nat_of_lt_succ fun k =>
        (larger (c (k + 1)) (hc (k + 1)) (a k).totient).choose_spec.2.2
    have ha (k : ℕ) : NeZero (a k) ∧ c k ∣ a k := by
      cases k with
      | zero =>
        have h := (larger (c 0) (hc 0) 0).choose_spec
        exact ⟨h.1, h.2.1⟩
      | succ k =>
        have h := (larger (c (k + 1)) (hc (k + 1)) (a k).totient).choose_spec
        exact ⟨h.1, h.2.1⟩
    let j := Function.surjInv hu
    refine ⟨fun i => a (j i), fun i => (ha _).1, fun i => ?_,
      hs.injective.comp (Function.injective_surjInv hu)⟩
    have hd : b (u (j i)) ∣ a (j i) := (ha _).2
    rwa [show u (j i) = i from Function.surjInv_eq hu i] at hd

end Secondgen.Admission.OddURH.WX03.Cyclotomic

end
