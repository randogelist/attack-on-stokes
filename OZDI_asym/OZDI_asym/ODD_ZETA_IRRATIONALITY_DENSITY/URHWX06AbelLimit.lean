import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06PowerStep
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Ring

/-!
# WX-06. Abel summation on the initial half-plane

The finite identity retains the last term of the L-series of the cumulative
error. Absolute convergence of that series makes the boundary term vanish.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter
open scoped Topology

def abelTerm (E : ℕ → ℂ) (n : ℕ) (s : ℂ) : ℂ :=
  E n * (decay n s - decay (n+1) s)

def abelTransform (E : ℕ → ℂ) (s : ℂ) : ℂ :=
  ∑' n, abelTerm E n s

/-- The L-series convention discards the value of the increment sequence at zero. -/
theorem abelTransform_finite {E v : ℕ → ℂ} (h0 : E 0 = 0)
    (hd : ∀ n : ℕ, E (n+1) - E n = v (n+1)) (s : ℂ) (N : ℕ) :
    (∑ n ∈ Finset.range N, abelTerm E n s) + LSeries.term E s N =
      ∑ n ∈ Finset.range (N+1), LSeries.term v s n := by
  have ht (n : ℕ) : LSeries.term E s n = E n * decay n s :=
    LSeries.term_def₀ h0 s n
  induction N with
  | zero => simp [LSeries.term_zero]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    conv_rhs => rw [Finset.sum_range_succ, ← ih]
    rw [ht (N+1), ht N, LSeries.term_of_ne_zero (Nat.succ_ne_zero N),
      div_eq_mul_decay, ← hd N, abelTerm]
    ring

/-- On the common half-plane of absolute convergence the Abel transform
agrees with the L-series of the increments. -/
theorem abelTransform_eq {E v : ℕ → ℂ} {s : ℂ} (h0 : E 0 = 0)
    (hd : ∀ n : ℕ, E (n+1) - E n = v (n+1)) (hE : SquareRootError E)
    (hs : 2 < s.re) (hv : LSeriesSummable v s)
    (ha : Summable (fun n => abelTerm E n s)) :
    abelTransform E s = LSeries v s := by
  have hs' : (3/2 : ℝ) < s.re := by linarith
  have he : Summable (LSeries.term E s) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := E) (s := s)
      (hE.abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr hs'))
  have hleft : Tendsto (fun N : ℕ =>
      (∑ n ∈ Finset.range N, abelTerm E n s) + LSeries.term E s N)
      atTop (𝓝 (abelTransform E s + 0)) :=
    ha.hasSum.tendsto_sum_nat.add he.tendsto_atTop_zero
  rw [add_zero] at hleft
  simp_rw [abelTransform_finite h0 hd s] at hleft
  have hsum : Summable (LSeries.term v s) := hv
  have hright : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N+1), LSeries.term v s n)
      atTop (𝓝 (LSeries v s)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique hleft hright

#print axioms abelTransform_finite
#print axioms abelTransform_eq

end Secondgen.Admission.OddURH.WX06

end
