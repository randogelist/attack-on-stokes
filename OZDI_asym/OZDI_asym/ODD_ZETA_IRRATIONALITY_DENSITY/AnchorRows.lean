import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.DyadicSites
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.RowContraction
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.FullRow
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Three binomial identities on centered odd zeta values

All changes of summation order use nonnegative real terms. The two odd
rows give rational totals. The even row gives the fixed point equation.
-/

noncomputable section

namespace Secondgen.Admission.Anchored

open OZDIAsym.OddDensity

private theorem sum_sites {b g : ℕ → ℝ} {a : ℝ} (hb : ∀ j, 0 ≤ b j)
    (hrow : ∀ i : ℕ, HasSum (fun j => b j * (1 / ((i:ℝ)+2)^(2*j+3))) (g i))
    (hs : HasSum g a) : HasSum (fun j => b j * centered j) a := by
  let F : ℕ × ℕ → ℝ := fun p => b p.2 * (1 / ((p.1:ℝ)+2)^(2*p.2+3))
  have hF : 0 ≤ F := fun _ => mul_nonneg (hb _) (by positivity)
  have ht : Summable F := by
    refine (summable_prod_of_nonneg hF).mpr ⟨fun i => (hrow i).summable, ?_⟩
    exact (hs.congr_fun fun i => (hrow i).tsum_eq).summable
  have ha : HasSum F a := by
    have e : (∑' p, F p) = a := (ht.hasSum.prod_fiberwise (g := g) hrow).unique hs
    exact e ▸ ht.hasSum
  have hswap : HasSum (fun p : ℕ × ℕ => F p.swap) a :=
    (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr ha
  exact hswap.prod_fiberwise fun j => (centered_sites j).mul_left (b j)

/-- Dyadic weights at odd order. -/
theorem dyadic_centered (k : ℕ) :
    HasSum (fun j : ℕ => ((2*j+2).choose (2*k+1) : ℝ) *
      (1/2:ℝ)^(2*j+2) * centered j) (1/(3:ℝ)^(2*k+2)) :=
  sum_sites (fun _ => by positivity)
    (fun i => odd_row k ((i:ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) i]))
    (odd_sites k)

/-- Unscaled weights at odd order. -/
theorem full_centered (k : ℕ) :
    HasSum (fun j : ℕ => ((2*j+2).choose (2*k+1) : ℝ) * centered j)
      ((1 + 1/(2:ℝ)^(2*k+2))/2) :=
  sum_sites (fun _ => by positivity) (full_odd_row k) (full_odd_sites k)

/-- The even row gives an absolutely summable combination of the same values. -/
theorem even_centered (k : ℕ) :
    HasSum (fun j => rowWeight k j * centered j)
      ((2-(1/2:ℝ)^(2*k+2))*centered k - 1/(2:ℝ)^(2*k+2) - 1/(3:ℝ)^(2*k+3)) :=
  sum_sites (fun _ => by unfold rowWeight; positivity)
    (fun i => even_row k ((i:ℝ)+2) (by linarith [Nat.cast_nonneg (α := ℝ) i]))
    (even_sites k)

def forcing (k : ℕ) : ℝ := 1/(2:ℝ)^(2*k+3) + 1/(3:ℝ)^(2*k+3)/2

theorem centered_fixed (k : ℕ) : centered k = forcing k + P centered k := by
  unfold P D forcing
  rw [(even_centered k).tsum_eq, pow_succ (2:ℝ) (2*k+2)]
  ring

/-- An exact reconstruction theorem, with a bound on the difference only. -/
theorem centered_unique {v : ℕ → ℝ} (hv : ∀ k, v k = forcing k + P v k)
    (hb : ∃ B : ℝ, ∀ j, |v j - centered j| ≤ B) : v = centered :=
  P_fixed_unique hv centered_fixed hb

#print axioms dyadic_centered
#print axioms full_centered
#print axioms even_centered
#print axioms centered_unique

end Secondgen.Admission.Anchored

end
