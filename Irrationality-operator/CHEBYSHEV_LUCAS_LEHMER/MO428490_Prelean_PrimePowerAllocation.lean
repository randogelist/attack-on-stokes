import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic

/-!
MO-428490 prime-power allocation across coprime factors.
Uses the native one-step escalation theorem with its exact exponent
parameters. This source is a prelean candidate pending native build.
-/

namespace OMA.MO428490_Prelean_PrimePowerAllocation

/-- If x and y are coprime, every prime power dividing their product
divides one factor in its entirety. -/
theorem prime_pow_dvd_mul_of_coprime
    {p e x y : ℕ} (hp : p.Prime) (hxy : Nat.Coprime x y)
    (hdiv : p^e ∣ x*y) :
    p^e ∣ x ∨ p^e ∣ y := by
  induction e with
  | zero =>
      simp
  | succ e ih =>
      have hlow : p^e ∣ x*y := by
        exact dvd_trans (by
          refine ⟨p, ?_⟩
          simp [pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc])
          hdiv
      rcases ih hlow with hpx | hpy
      · have hstep :
            p^(e+1) ∣ x ∨ p^(0+1) ∣ y :=
          Nat.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
            (p := p) (m := x) (n := y) (k := e) (l := 0)
            hp hpx (by simp) (by simpa [pow_succ] using hdiv)
        rcases hstep with hx | hy
        · exact Or.inl hx
        · by_cases he : e = 0
          · subst e
            exact Or.inr (by simpa using hy)
          · have hpX : p ∣ x :=
              dvd_trans (dvd_pow_self p (Nat.pos_of_ne_zero he)) hpx
            have hpY : p ∣ y := by simpa using hy
            have hone : p = 1 :=
              Nat.eq_one_of_dvd_coprimes hxy hpX hpY
            exact (hp.ne_one hone).elim
      · have hstep :
            p^(0+1) ∣ x ∨ p^(e+1) ∣ y :=
          Nat.succ_dvd_or_succ_dvd_of_succ_sum_dvd_mul
            (p := p) (m := x) (n := y) (k := 0) (l := e)
            hp (by simp) hpy (by simpa [pow_succ] using hdiv)
        rcases hstep with hx | hy
        · by_cases he : e = 0
          · subst e
            exact Or.inl (by simpa using hx)
          · have hpX : p ∣ x := by simpa using hx
            have hpY : p ∣ y :=
              dvd_trans (dvd_pow_self p (Nat.pos_of_ne_zero he)) hpy
            have hone : p = 1 :=
              Nat.eq_one_of_dvd_coprimes hxy hpX hpY
            exact (hp.ne_one hone).elim
        · exact Or.inr hy

end OMA.MO428490_Prelean_PrimePowerAllocation
