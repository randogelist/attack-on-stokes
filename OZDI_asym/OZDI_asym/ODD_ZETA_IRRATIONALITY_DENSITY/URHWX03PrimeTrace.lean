import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03FullSplit
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Permutation
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckePlaceSeries

/-!
# WX-03. The first prime trace of an arbitrary target field

Apply the WX-01 place series with every local parameter equal to one.
At a rational prime its logarithmic coefficient counts just the places
of norm p. For p congruent to one at a common multiple of the original
moduli, the same coefficient on the Dirichlet side is the list length.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.Descent

open NumberField TheEndOfRH WX01.PlaceLog
open scoped Classical

local instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

variable (K : Type) [Field K] [NumberField K]

theorem field_log : EulerLog (coeff (fun _ : WX02.Place K => (1 : ℂ))) (dedekindZeta K) := by
  let a := fun _ : WX02.Place K => (1 : ℂ)
  have ha (v : WX02.Place K) : ‖a v‖ ≤ 1 := by simp [a]
  refine ⟨coeff_vanish _ not_isPrimePow_one, fun s hs => ⟨summable ha hs, ?_⟩⟩
  apply (WX02.full_euler K hs).unique
  simpa only [a, one_mul] using WX01.PlaceLog.hasProd ha hs

variable {k : ℕ} (A : Fin k → Label)

def OnRight : Prop :=
  ∀ s : ℂ, 1 < s.re → (∏ i, (A i).value s) = dedekindZeta K s

theorem prime_trace (h : OnRight K A) (p : Nat.Primes) :
    (∑ i, (A i).χ p.val) = (primeCount K p : ℂ) := by
  have he := (Lists.log_product A).coeff_eq (field_log K) h p.property.ne_zero
  rw [Finset.sum_apply, WX01.PlaceLog.coeff_prime _ p.property] at he
  refine (Finset.sum_congr rfl fun i _ => ((A i).coeff_prime p.property).symm).trans ?_
  exact he.trans (by simp [traceOne, primeCount])

variable {n : ℕ} [NeZero n]

theorem prime_count_of_one (h : OnRight K A) (ha : ∀ i, (A i).q ∣ n)
    (p : Nat.Primes) (hp : (p.val : ZMod n) = 1) : primeCount K p = k := by
  have ht := prime_trace K A h p
  have hχ (i : Fin k) : (A i).χ p.val = 1 := by
    have he := congrArg (ZMod.castHom (ha i) (ZMod (A i).q)) hp
    rw [map_natCast, map_one] at he
    rw [he, map_one]
  have hc : (k : ℂ) = primeCount K p := by simpa [hχ] using ht
  exact_mod_cast hc.symm

theorem prime_count_at_split (h : OnRight K A) (ha : ∀ i, (A i).q ∣ n)
    (B : Type) [Field B] [NumberField B] [IsCyclotomicExtension {n} ℚ B]
    (p : Nat.Primes) (hp : ¬ p.val ∣ n) (hf : Pole.degree B p = 1) :
    primeCount K p = k := by
  apply prime_count_of_one K A h ha p
  rw [Pole.degree, IsCyclotomicExtension.Rat.inertiaDegIn_eq_of_not_dvd
    (m := n) p.val B hp] at hf
  exact orderOf_eq_one_iff.mp hf

end Secondgen.Admission.OddURH.WX03.Descent

end
