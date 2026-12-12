import KTheta6N.Spine.P10Small
import KTheta6N.Spine.SmallNewton

/-!
Candidate refinement for the concrete small-prime polynomial part.
The monic denominator removes 16n degrees. Thus the Newton data are only
needed at 0,...,18n+1, rather than 0,...,34n+1. The estimates on those
values and on the residues are NOT proved here. No local Lean run has been
performed.
-/

namespace KTheta.SmallFocus.PolynomialPart

open Polynomial Finset
open scoped BigOperators

noncomputable section

def concretePart (n : ℕ) (i j : Fin (6*n)) : ℚ[X] :=
  Apery.polyPart (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
    (Apery.PlK (8*n))

/-- The actual quotient has degree at most 18n+1. -/
theorem concretePart_degree (n : ℕ) (i j : Fin (6*n)) :
    (concretePart n i j).natDegree ≤ 18*n+1 := by
  have hpull := Phase6Small.pull_natDegree_le (8*n)
    (Phase5Small.entryNumerator n i j)
  have hentry := Phase6Small.entryNumerator_natDegree_le n i j
  have hpart := Apery.natDegree_polyPart_le
    (Apery.pull (8*n) (Phase5Small.entryNumerator n i j)) (Apery.PlK (8*n))
  rw [Apery.card_PlK] at hpart
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [concretePart]
  omega

/-- Newton's tau estimate at the shorter, actual degree, weakened to the
frozen 34n+2 logarithmic loss. -/
theorem tau_depth_of_short_values (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n))
    (hv : ∀ m ≤ 18*n+1,
      Apery.VG p ((concretePart n i j).eval (m : ℚ))
        (-(2 * (Nat.log p (34*n+2) : ℚ)))) :
    Apery.VG p (Apery.tau (concretePart n i j))
      (CustomSmallEntry.entryDepth n p) := by
  have ht := Apery.tau_bound (p := p) (P := concretePart n i j)
    (d := 18*n+1) (β := -(2 * (Nat.log p (34*n+2) : ℚ)))
    (concretePart_degree n i j) hv
  have hlogN : Nat.log p ((18*n+1)+1) ≤ Nat.log p (34*n+2) :=
    Nat.log_mono_right (by omega)
  have hlog : (Nat.log p ((18*n+1)+1) : ℚ) ≤ Nat.log p (34*n+2) := by
    exact_mod_cast hlogN
  apply ht.mono
  unfold CustomSmallEntry.entryDepth
  linarith

/-- The shortened Newton data and signed-pole estimates imply the actual
matrix-entry bound; neither family of estimates is assumed proved. -/
theorem concrete_entry_of_short_values_and_residues (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n))
    (hv : ∀ m ≤ 18*n+1,
      Apery.VG p ((concretePart n i j).eval (m : ℚ))
        (-(2 * (Nat.log p (34*n+2) : ℚ))))
    (hr : ∀ r ∈ Apery.PlK (8*n),
      Apery.VG p (Apery.resP
        (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n)) r) (-(Nat.log p (34*n+2) : ℚ))) :
    Apery.GV p (Phase3Small.concreteMatrix n i j) (CustomSmallEntry.entryDepth n p) := by
  rw [Phase5Small.concreteMatrix_entry, Apery.μX_eq_tauX]
  unfold Apery.tauX
  have hc : Apery.GV p (Polynomial.C (Apery.tau (concretePart n i j)))
      (CustomSmallEntry.entryDepth n p) :=
    Apery.GV.C (tau_depth_of_short_values n p i j hv)
  have hpoles : Apery.GV p
      (∑ r ∈ Apery.PlK (8*n), Polynomial.C (Apery.resP
          (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
          (Apery.PlK (8*n)) r) *
        (Polynomial.C (Apery.H5 (Apery.dd r)) - Polynomial.X))
      (CustomSmallEntry.entryDepth n p) := by
    apply Apery.GV.sum
    intro r hmem
    have hlog : (0 : ℚ) ≤ Nat.log p (34*n+2) := by positivity
    have h24 : (0 : ℚ) ≤ padicValNat p 24 := by positivity
    have hh := CustomSmall.harmonic_pole_depth n p (Apery.dd r)
      (Phase2Small.signed_pole_index_le n r hmem)
    have hx : Apery.GV p (Polynomial.X : ℚ[X])
        (-(5 * (Nat.log p (34*n+2) : ℚ))) :=
      Apery.GV.X.mono (by nlinarith only [hlog])
    have hterm := Apery.GV.C_mul (hr r hmem) ((Apery.GV.C hh).sub hx)
    apply hterm.mono
    dsimp [CustomSmallEntry.entryDepth]
    nlinarith only [h24]
  simpa only [concretePart] using hc.add hpoles

/-- The paper's shifted consecutive Newton nodes suffice for the same
entry estimate. The valuations at those nodes and at signed poles remain
explicit hypotheses. -/
theorem concrete_entry_of_shifted_values_and_residues (n p : ℕ) [Fact p.Prime]
    (i j : Fin (6*n))
    (hv : ∀ m ≤ 18*n+1,
      Apery.VG p ((concretePart n i j).eval (((8*n+1 : ℕ) : ℚ) + m))
        (-(2 * (Nat.log p (34*n+2) : ℚ))))
    (hr : ∀ r ∈ Apery.PlK (8*n),
      Apery.VG p (Apery.resP
        (Apery.pull (8*n) (Phase5Small.entryNumerator n i j))
        (Apery.PlK (8*n)) r) (-(Nat.log p (34*n+2) : ℚ))) :
    Apery.GV p (Phase3Small.concreteMatrix n i j) (CustomSmallEntry.entryDepth n p) := by
  have hvalues := KTheta.SmallFocus.Newton.values_of_shifted_values p (18*n+1)
    (-(2 * (Nat.log p (34*n+2) : ℚ))) (concretePart n i j)
    ((8*n+1 : ℕ) : ℤ) (concretePart_degree n i j) (by
      intro m hm
      simpa only [Int.cast_natCast] using hv m hm)
  apply concrete_entry_of_short_values_and_residues n p i j ?_ hr
  intro m hm
  simpa only [Int.cast_natCast] using hvalues (m : ℤ)

end
end KTheta.SmallFocus.PolynomialPart
