import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06AbelAnalytic
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06PoleList
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Sample

/-!
# WX-06. Discrete polar subtraction and the exact Dirichlet series

The square-root bound implies absolute convergence of the series of
increments near 3. This removes the separate 5/4 moment on the direct route.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter LanglandsAssembly
open LanglandsAssembly.GrandRHArithmeticSkeleton LanglandsAssembly.GrandRHNativeAnalyticClosure
open scoped Topology

variable {S : AutomorphicData}

def primeRow (S : AutomorphicData) (d : S.Datum) (n : ℕ) : ℂ :=
  if 2 ≤ n then S.vonMangoldt d n else 0

def polarError (S : AutomorphicData) (d : S.Datum) (B : PoleList) : ℕ → ℂ :=
  centeredPrime S d B.mainTerm

theorem SquareRootError.increment_summable {E v : ℕ → ℂ} (he : SquareRootError E)
    (h0 : E 0 = 0) (hd : ∀ n : ℕ, E (n+1) - E n = v (n+1))
    {s : ℂ} (hs : 2 < s.re) : LSeriesSummable v s := by
  have hs' : (3/2:ℝ) < s.re := by linarith
  have h : Summable (LSeries.term E s) :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (f := E) (s := s)
      (he.abscissa.trans_lt (EReal.coe_lt_coe_iff.mpr hs'))
  have ha := he.abel_summable h0 (s := s) (by linarith)
  have ht := (summable_nat_add_iff (f := LSeries.term E s) 1).mpr h
  unfold LSeriesSummable
  apply (summable_nat_add_iff 1).mp
  refine (ht.sub (h.sub ha)).congr ?_
  intro n
  change LSeries.term E s (n+1) - (LSeries.term E s n - abelTerm E n s) =
    LSeries.term v s (n+1)
  rw [LSeries.term_def₀ h0, LSeries.term_def₀ h0,
    LSeries.term_of_ne_zero (Nat.succ_ne_zero n), ← hd n, div_eq_mul_decay]
  unfold abelTerm decay
  ring

theorem polarError_zero (S : AutomorphicData) (d : S.Datum) (B : PoleList) :
    polarError S d B 0 = 0 := by
  have empty : Finset.Icc 2 (0 : ℕ) = ∅ := Finset.Icc_eq_empty_of_lt (by norm_num)
  simp [polarError, centeredPrime, empty, B.main_zero]

theorem polarError_step (S : AutomorphicData) (d : S.Datum) (B : PoleList) (n : ℕ) :
    polarError S d B (n+1) - polarError S d B n = (primeRow S d - B.row) (n+1) := by
  have hp : (∑ k ∈ Finset.Icc 2 (n+1), S.vonMangoldt d k) =
      primeRow S d (n+1) + ∑ k ∈ Finset.Icc 2 n, S.vonMangoldt d k := by
    by_cases hn : 2 ≤ n+1
    · have hset : Finset.Icc 2 (n+1) = insert (n+1) (Finset.Icc 2 n) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert (by simp), primeRow, if_pos hn]
    · have e : Finset.Icc 2 (n+1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      have e' : Finset.Icc 2 n = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      simp [e, e', primeRow, hn]
  unfold polarError centeredPrime
  rw [hp, Pi.sub_apply, ← B.main_step n]
  ring

theorem eulerSeries_decomposition (S : AutomorphicData)
    (d : S.Datum) (B : PoleList) (he : SquareRootError (polarError S d B))
    {w : ℂ} (hw : 2 < (primeCayley w).re) :
    eulerSeries S d w = B.polar (primeCayley w) +
      (abelTransform (polarError S d B) (primeCayley w) + B.regular (primeCayley w)) := by
  obtain ⟨hb, hb'⟩ := B.row_series hw
  have hz := polarError_zero S d B
  have ha := he.abel_summable hz (s := primeCayley w) (by linarith)
  have hv := he.increment_summable hz (polarError_step S d B) hw
  have heq := abelTransform_eq hz (polarError_step S d B) he hw hv ha
  have hr : LSeriesSummable (primeRow S d) (primeCayley w) := by
    simpa only [sub_add_cancel] using hv.add hb
  change LSeries (primeRow S d) (primeCayley w) = _
  rw [heq, LSeries_sub hr hb, hb']
  ring

end Secondgen.Admission.OddURH.WX06

end
