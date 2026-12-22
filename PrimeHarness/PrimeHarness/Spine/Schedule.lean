import PrimeHarness.Spine.Criteria

/-!
Prime-only input. The zero-based depth is the valuation minus one.
The positive level used by the coefficient tests is the valuation itself
for odd primes, with the convention that p = 2 selects level 1.
-/
set_option autoImplicit false

namespace PrimeHarness

def dyadicDepth (p : ℕ) : ℕ := padicValNat 2 (p - 1) - 1

def primeLevel (p : ℕ) : ℕ := dyadicDepth p + 1

/-- At each depth, Dirichlet's theorem in a fixed reduced progression
gives arbitrarily large prime inputs. No distribution of real phases is used. -/
theorem dyadic_rich : Rich dyadicDepth := by
  intro d B
  let t : ℕ := 2 ^ (d + 1)
  have ht : t ≠ 0 := pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)
  have hc : (t + 1).Coprime 2 := by
    apply Nat.coprime_two_right.mpr
    refine ⟨2 ^ d, ?_⟩
    unfold t
    rw [pow_succ] <;> ring
  have hq : 2 ^ (d + 2) ≠ (0 : ℕ) := by positivity
  obtain ⟨p, hlarge, hp, hmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max B (t+1)) hq (hc.pow_right (d+2))
  obtain ⟨hb, ha⟩ := max_lt_iff.mp hlarge
  obtain ⟨r, hr⟩ := (Nat.modEq_iff_dvd' ha.le).mp hmod.symm
  have hpow : 2 ^ (d+2) = t * 2 := pow_succ (2 : ℕ) (d+1)
  rw [hpow] at hr
  have he : p - 1 = t * (2*r + 1) := by
    have e : p - 1 = (p - (t+1)) + t := by omega
    rw [e, hr]
    ring
  have hodd : ¬ 2 ∣ 2*r + 1 := by omega
  have htr : 2*r+1 ≠ 0 := by omega
  refine ⟨p, hp, hb.le, ?_⟩
  unfold dyadicDepth
  have hv : padicValNat 2 t = d+1 :=
    padicValNat.prime_pow (p := 2) (d+1)
  rw [he, padicValNat.mul (p := 2) ht htr, hv,
    padicValNat.eq_zero_of_not_dvd hodd, Nat.add_zero, Nat.add_sub_cancel]

/-- The guarded Boolean entry point with only the prime as external input. -/
def primeInput (C : Test) (p : ℕ) : Bool := functional C primeLevel p

theorem primeInput_iff (C : Test) (p : ℕ) :
    primeInput C p = true ↔ Nat.Prime p ∧ C (primeLevel p) p = true :=
  functional_iff C primeLevel p

theorem positive_passes (H : Harness) (h : H.AllValid) :
    PrimePasses H.check primeLevel := by
  intro D
  obtain ⟨B, hB⟩ := H.eventual (D+1) (h (D+1))
  obtain ⟨p, hp, hge, hd⟩ := dyadic_rich D B
  have he : primeLevel p = D+1 := by simp only [primeLevel, hd]
  refine ⟨p, (Nat.le_succ D).trans he.ge, (functional_iff H.check primeLevel p).mpr ⟨hp, ?_⟩⟩
  simpa only [he] using hB p hge

end PrimeHarness
