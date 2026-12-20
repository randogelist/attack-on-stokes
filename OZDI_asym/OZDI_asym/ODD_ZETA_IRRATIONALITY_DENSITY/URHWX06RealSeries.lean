import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Mellin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.NumberTheory.LSeries.Linearity

/-!
# WX-06. The L-series of twice the real part

The coefficient bound uses only the real part of the original sequence.
Conjugating its coefficients reflects the argument of the L-series.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open scoped ComplexConjugate

def twiceReal (E : ℕ → ℂ) (n : ℕ) : ℂ := E n + conj (E n)

theorem twiceReal_bound {E : ℕ → ℂ} (h : HalfBound (fun n => (E n).re)) :
    SquareRootError (twiceReal E) := by
  constructor
  · intro ε hε
    obtain ⟨C, hC, hb⟩ := h ε hε
    refine ⟨C + C, add_nonneg hC hC, ?_⟩
    intro X
    simp only [twiceReal, Complex.add_re, Complex.conj_re, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hb X) (hb X))
  · intro ε _
    refine ⟨0, le_rfl, ?_⟩
    intro X
    simp [twiceReal]

private theorem conjugate_terms (E : ℕ → ℂ) (s : ℂ) :
    LSeries.term (fun n => conj (E n)) s =
      fun n => conj (LSeries.term E (conj s) n) := by
  funext n
  by_cases hn : n = 0
  · simp [hn]
  have harg : (n : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_ne_zero.symm
  have hp : conj ((n : ℂ) ^ conj s) = (n : ℂ) ^ s := by
    rw [← Complex.conj_cpow (n : ℂ) s harg, Complex.conj_natCast]
  simp only [LSeries.term_of_ne_zero hn, map_div₀, hp]

theorem twiceReal_LSeries {E : ℕ → ℂ} {s : ℂ} (h : LSeriesSummable E s) :
    LSeries (twiceReal E) s = LSeries E s + conj (LSeries E (conj s)) := by
  have hs : LSeriesSummable E (conj s) :=
    (LSeriesSummable_iff_of_re_eq_re (Complex.conj_re s)).mpr h
  have hc : LSeriesHasSum (fun n => conj (E n)) s (conj (LSeries E (conj s))) := by
    rw [LSeriesHasSum, conjugate_terms]
    exact Complex.hasSum_conj'.mpr hs.LSeriesHasSum
  exact (h.LSeriesHasSum.add hc).LSeries_eq

#print axioms twiceReal_bound
#print axioms twiceReal_LSeries

end Secondgen.Admission.OddURH.WX06

end
