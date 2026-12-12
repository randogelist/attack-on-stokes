/- Modified for KTheta6N. Local import names are scoped to this package. See NOTICE.md. -/
import KTheta6N.Spine.KThetaStage2Middle
import KTheta6N.Spine.Apery_Arith_TEntry

/-!
# The exact compact functional as a full-denominator functional

This module proves equality in Q[X], rather than equality only after evaluation
at zeta(5).  The full numerator is D_n^5 P and its denominator is D_(8n);
the compact numerator is D_n^4 P and its denominator is T_n.

The imported arithmetic theorem is generic in K and in the numerator roots.
No theorem about the 40n/3n/37n Apery family is used below.

Portions of the monic-division and residue arguments follow mo271/Zeta5,
commit 7fe736760f4b96bfdb4334b68e3b3124ecbe10b0, Apache-2.0.
This candidate has not been run through Lean locally.
-/

open Polynomial Finset
open scoped BigOperators

noncomputable section
namespace KTheta.NormMiddle

theorem D_eq (n : ℕ) : Family.D n = Apery.D n := rfl

theorem moment_eq (e : ℕ) : Family.moment e = Apery.μmono e := by
  unfold Family.moment Apery.μmono
  push_cast
  ring

theorem polyMoment_eq (Q : ℚ[X]) : Family.polyMoment Q = Apery.μpoly Q := by
  simp only [Family.polyMoment, Apery.μpoly, moment_eq]

theorem poleConst_eq (a : ℕ) :
    Family.poleConst a = -(a : ℚ)^4 * Apery.H5 a - 1/4 + 1/(2*(a : ℚ)) := by
  unfold Family.poleConst Family.harmonic5 Apery.H5
  ring

theorem poles_partition (n : ℕ) :
    Icc 1 (8*n) = Icc 1 n ∪ Family.poles n := by
  ext a
  simp only [Finset.mem_union, Finset.mem_Icc, Family.poles]
  omega

theorem poles_disjoint (n : ℕ) : Disjoint (Icc 1 n) (Family.poles n) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  omega

theorem D_factor (n : ℕ) : Apery.D (8*n) = Family.D n * Family.T n := by
  unfold Apery.D Family.D Family.T
  rw [poles_partition, Finset.prod_union (poles_disjoint n)]

theorem T_monic (n : ℕ) : (Family.T n).Monic := by
  unfold Family.T
  exact monic_prod_of_monic _ _ fun a _ => monic_X_add_C _

/-- Cancelling a common monic factor preserves the polynomial quotient,
including zero numerators and constant denominators. -/
theorem divByMonic_cancel_common (A B P : ℚ[X]) (hA : A.Monic) (hB : B.Monic) :
    (A * P) /ₘ (A * B) = P /ₘ B := by
  refine (div_modByMonic_unique (P /ₘ B) (A * (P %ₘ B)) (hA.mul hB)
    ⟨?_, ?_⟩).1
  · have h := modByMonic_add_div P B
    linear_combination A * h
  · by_cases hr : P %ₘ B = 0
    · rw [hr, mul_zero, degree_zero, degree_eq_natDegree (hA.mul hB).ne_zero]
      exact WithBot.bot_lt_coe _
    · have hrem : (P %ₘ B).natDegree < B.natDegree := by
        have h := degree_modByMonic_lt P hB
        rw [degree_eq_natDegree hr, degree_eq_natDegree hB.ne_zero] at h
        exact_mod_cast h
      rw [degree_eq_natDegree (mul_ne_zero hA.ne_zero hr),
        degree_eq_natDegree (hA.mul hB).ne_zero,
        natDegree_mul hA.ne_zero hr, natDegree_mul hA.ne_zero hB.ne_zero]
      exact_mod_cast (Nat.add_lt_add_left hrem A.natDegree)

theorem quotient_cancel (n : ℕ) (A : ℚ[X]) :
    (Family.D n * A) /ₘ Apery.D (8*n) = A /ₘ Family.T n := by
  rw [D_factor]
  exact divByMonic_cancel_common _ _ _ (by rw [D_eq]; exact Apery.D_monic n)
    (T_monic n)

theorem T_eval_zero {n a : ℕ} (ha : a ∈ Family.poles n) :
    (Family.T n).eval (Family.node a) = 0 := by
  rw [Family.T, eval_prod]
  apply Finset.prod_eq_zero ha
  simp [Family.node]

theorem derivative_T_eval {n a : ℕ} (ha : a ∈ Family.poles n) :
    (derivative (Family.T n)).eval (Family.node a) = Middle.residueDen n a := by
  rw [Family.T, derivative_prod_finset, eval_finsetSum, Finset.sum_eq_single a]
  · simp only [derivative_add, derivative_X, derivative_C, add_zero, eval_mul,
      eval_one, mul_one, eval_prod, eval_add, eval_X, eval_C]
    unfold Middle.residueDen
    exact Finset.prod_congr rfl fun b _ => by simp [Family.node]
  · intro b _ hb
    rw [eval_mul, eval_prod]
    exact mul_eq_zero_of_left
      (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hb.symm, ha⟩)
        (by simp [Family.node])) _
  · intro h
    exact absurd ha h

theorem derivative_D_eval {n a : ℕ} (ha : a ∈ Family.poles n) :
    (derivative (Apery.D (8*n))).eval (Family.node a) =
      (Family.D n).eval (Family.node a) * Middle.residueDen n a := by
  rw [D_factor, derivative_mul, eval_add, eval_mul, eval_mul,
    T_eval_zero ha, mul_zero, zero_add, derivative_T_eval ha]

theorem full_residue_low {n a : ℕ} (ha : a ∈ Icc 1 n) (A : ℚ[X]) :
    Apery.res (8*n) (Family.D n * A) a = 0 := by
  unfold Apery.res
  rw [eval_mul, D_eq, Apery.eval_D_eq_zero ha, zero_mul, zero_div]

theorem full_residue_high {n a : ℕ} (ha : a ∈ Family.poles n) (A : ℚ[X]) :
    Apery.res (8*n) (Family.D n * A) a = Middle.numeratorResidue n a A := by
  have hDn : (Family.D n).eval (Family.node a) ≠ 0 := by
    rw [D_eq]
    exact Apery.eval_D_ne_zero (by have h := (Finset.mem_Icc.mp ha).1; omega)
  change (Family.D n * A).eval (Family.node a) /
      (derivative (Apery.D (8*n))).eval (Family.node a) =
    A.eval (Family.node a) / Middle.residueDen n a
  rw [eval_mul, derivative_D_eval ha]
  field_simp [hDn, Middle.residueDen_ne_zero n a] <;> ring

theorem sum_full_residues (n : ℕ) (A : ℚ[X]) (w : ℕ → ℚ) :
    (∑ a ∈ Icc 1 (8*n), Apery.res (8*n) (Family.D n * A) a * w a) =
      ∑ a ∈ Family.poles n, Middle.numeratorResidue n a A * w a := by
  rw [poles_partition, Finset.sum_union (poles_disjoint n)]
  rw [Finset.sum_eq_zero (fun a ha => by rw [full_residue_low ha, zero_mul]), zero_add]
  exact Finset.sum_congr rfl fun a ha => by rw [full_residue_high ha]

/-- The reduced-denominator polynomial functional, with exactly the FIX9
Bernoulli moments and pole constants. -/
def reducedMu (n : ℕ) (A : ℚ[X]) : ℚ[X] :=
  C (∑ a ∈ Family.poles n, Middle.numeratorResidue n a A * (a : ℚ)^4) * X +
    C (Family.polyMoment (A /ₘ Family.T n) +
      ∑ a ∈ Family.poles n, Middle.numeratorResidue n a A * Family.poleConst a)

/-- Exact full-denominator versus reduced-denominator equality in Q[X]. -/
theorem muX_reduced (n : ℕ) (A : ℚ[X]) :
    Apery.μX (8*n) (Family.D n * A) = reducedMu n A := by
  rw [Apery.μX_eq, quotient_cancel, sum_full_residues, sum_full_residues]
  simp only [reducedMu, polyMoment_eq, poleConst_eq]

/-- The exponent five is exact: one factor cancels against the denominator. -/
theorem muX_D_five (n : ℕ) (P : ℚ[X]) :
    Apery.μX (8*n) (Family.D n ^ 5 * P) = reducedMu n (Family.D n ^ 4 * P) := by
  have h : Family.D n ^ 5 * P = Family.D n * (Family.D n ^ 4 * P) := by ring
  rw [h, muX_reduced]

theorem compact_residue (n k a : ℕ) :
    Middle.numeratorResidue n a (Family.D n ^ 4 * X ^ k) =
      Family.residue n a * Family.node a ^ k := by
  simp only [Middle.numeratorResidue, Family.residue, Middle.residueDen,
    eval_mul, eval_pow, eval_X]
  ring

theorem reducedMu_monomial (n k : ℕ) :
    reducedMu n (Family.D n ^ 4 * X ^ k) =
      X * C (Family.slopeMoment n k) + C (Family.constMoment n k) := by
  simp only [reducedMu, compact_residue, Family.slopeMoment, Family.constMoment,
    Family.quotient]
  ring

/-- The actual affine matrix entry, not only its value at xi. -/
theorem muX_monomial (n k : ℕ) :
    Apery.μX (8*n) (Family.D n ^ 5 * X ^ k) =
      X * C (Family.slopeMoment n k) + C (Family.constMoment n k) := by
  rw [muX_D_five, reducedMu_monomial]

theorem pencil_entry (n : ℕ) (i j : Fin (6*n)) :
    Family.pencil n i j =
      Apery.μX (8*n) (Family.D n ^ 5 * X ^ (i.val + j.val)) := by
  rw [muX_monomial]
  rfl

private theorem quotient_add {q : ℚ[X]} (hq : q.Monic) (P Q : ℚ[X]) :
    (P + Q) /ₘ q = P /ₘ q + Q /ₘ q := by
  refine (div_modByMonic_unique (P /ₘ q + Q /ₘ q) (P %ₘ q + Q %ₘ q) hq
    ⟨?_, ?_⟩).1
  · have h1 := modByMonic_add_div P q
    have h2 := modByMonic_add_div Q q
    rw [mul_add]
    linear_combination h1 + h2
  · exact (degree_add_le _ _).trans_lt
      (max_lt (degree_modByMonic_lt _ hq) (degree_modByMonic_lt _ hq))

private theorem quotient_C_mul {q : ℚ[X]} (hq : q.Monic) (c : ℚ) (P : ℚ[X]) :
    (C c * P) /ₘ q = C c * (P /ₘ q) := by
  refine (div_modByMonic_unique (C c * (P /ₘ q)) (C c * (P %ₘ q)) hq
    ⟨?_, ?_⟩).1
  · have h := modByMonic_add_div P q
    linear_combination C c * h
  · rw [← smul_eq_C_mul]
    exact (degree_smul_le _ _).trans_lt (degree_modByMonic_lt _ hq)

private theorem mupoly_add (P Q : ℚ[X]) :
    Apery.μpoly (P + Q) = Apery.μpoly P + Apery.μpoly Q := by
  unfold Apery.μpoly
  exact Polynomial.sum_add_index _ _ _ (fun _ => by simp) (fun _ _ _ => by ring)

private theorem mupoly_C_mul (c : ℚ) (P : ℚ[X]) :
    Apery.μpoly (C c * P) = c * Apery.μpoly P := by
  unfold Apery.μpoly
  rw [← smul_eq_C_mul, Polynomial.sum_smul_index _ _ _ (fun _ => by simp),
    Polynomial.sum, Polynomial.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem muX_add (K : ℕ) (P Q : ℚ[X]) :
    Apery.μX K (P + Q) = Apery.μX K P + Apery.μX K Q := by
  unfold Apery.μX
  rw [quotient_add (Apery.D_monic K), mupoly_add, map_add]
  simp only [eval_add, add_div, map_add, add_mul, Finset.sum_add_distrib]
  ring

theorem muX_C_mul (K : ℕ) (c : ℚ) (P : ℚ[X]) :
    Apery.μX K (C c * P) = C c * Apery.μX K P := by
  unfold Apery.μX
  rw [quotient_C_mul (Apery.D_monic K), mupoly_C_mul, map_mul, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [eval_mul, eval_C, mul_div_assoc, map_mul]
  ring

theorem muX_sum {ι : Type*} (K : ℕ) (s : Finset ι) (f : ι → ℚ[X]) :
    Apery.μX K (∑ i ∈ s, f i) = ∑ i ∈ s, Apery.μX K (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := muX_C_mul K 0 0
    simpa using h
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, muX_add, ih]

/-- Row orientation: index a selects a basis polynomial, k a monomial. -/
def coeffMatrix {h : ℕ} (E : Fin h → ℚ[X]) : Matrix (Fin h) (Fin h) ℚ :=
  Matrix.of fun a k => (E a).coeff k

theorem expand_basis {h : ℕ} (E : Fin h → ℚ[X])
    (hE : ∀ a, (E a).natDegree < h) (a : Fin h) :
    E a = ∑ k : Fin h, C (coeffMatrix E a k) * X ^ (k : ℕ) := by
  conv_lhs => rw [as_sum_range' (E a) h (hE a)]
  rw [Finset.sum_range (fun k => monomial k ((E a).coeff k))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeffMatrix, Matrix.of_apply, C_mul_X_pow_eq_monomial]

/-- Exact equality of the full-functional matrix and the change of basis of
the compact FIX9 pencil.  There are no p-adic hypotheses here. -/
theorem basis_matrix (n : ℕ) (E : Fin (6*n) → ℚ[X])
    (hE : ∀ a, (E a).natDegree < 6*n) :
    (Matrix.of fun a b => Apery.μX (8*n) (Family.D n ^ 5 * E a * E b)) =
      (coeffMatrix E).map C * Family.pencil n * ((coeffMatrix E).map C).transpose := by
  refine Matrix.ext fun a b => ?_
  have hexp : Family.D n ^ 5 * E a * E b =
      ∑ k : Fin (6*n), ∑ l : Fin (6*n),
        C (coeffMatrix E a k * coeffMatrix E b l) *
          (Family.D n ^ 5 * X ^ ((k : ℕ) + (l : ℕ))) := by
    rw [expand_basis E hE a, expand_basis E hE b]
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [C_mul, pow_add]
    ring
  rw [Matrix.of_apply, hexp, muX_sum]
  simp only [muX_sum, muX_C_mul, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, pencil_entry, Finset.sum_mul, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [C_mul]
  ring

theorem basis_det (n : ℕ) (E : Fin (6*n) → ℚ[X])
    (hE : ∀ a, (E a).natDegree < 6*n) (hU : (coeffMatrix E).det = 1) :
    (Matrix.of fun a b => Apery.μX (8*n) (Family.D n ^ 5 * E a * E b)).det =
      Family.delta n := by
  have hc : ((coeffMatrix E).map C).det = 1 := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hU, map_one]
  rw [basis_matrix n E hE]
  simp only [Matrix.det_mul, Matrix.det_transpose, hc, one_mul, mul_one,
    Family.delta]

/-- A rational bilateral bound suffices; the determinant sum removes the
half-integral entry thresholds exactly. -/
theorem F_GV_of_full_entries (n p : ℕ) [Fact p.Prime]
    (E : Fin (6*n) → ℚ[X]) (hE : ∀ a, (E a).natDegree < 6*n)
    (hU : (coeffMatrix E).det = 1) (t : Fin (6*n) → ℚ)
    (hentry : ∀ a b, Apery.GV p
      (Apery.μX (8*n) (Family.D n ^ 5 * E a * E b)) ((t a + t b)/2 - 4)) :
    Apery.GV p (Family.F n)
      ((padicValRat p (Family.scale n) : ℚ) + (∑ a, t a) - 24*n) := by
  let M := Matrix.of fun a b => Apery.μX (8*n) (Family.D n ^ 5 * E a * E b)
  have hdet := Apery.det_GV M (fun a => t a/2 - 2) (fun a => t a/2 - 2)
    (fun a b => by
      convert hentry a b using 1 <;> (try dsimp [M]) <;> ring)
  have hw : (∑ a, (t a/2 - 2)) + (∑ a, (t a/2 - 2)) =
      (∑ a, t a) - 24*n := by
    simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  rw [hw] at hdet
  have hm : M.det = Family.delta n := basis_det n E hE hU
  rw [hm] at hdet
  have hs : Apery.VG p (Family.scale n) (padicValRat p (Family.scale n) : ℚ) :=
    Or.inr le_rfl
  simpa only [Family.F, add_sub_assoc] using Apery.GV.C_mul hs hdet

/-- No two distinct poles in [-K,K] differ by a nonzero multiple of p^2.
This discharges separation, including cross-sign and zero residue classes. -/
theorem sep_poles (K p : ℕ) (hK : 2*K < p^2) :
    Apery.Sep p (Apery.PlK K) := by
  have hbounds : ∀ r ∈ Apery.PlK K, -(K : ℤ) ≤ r ∧ r ≤ (K : ℤ) := by
    intro r hr
    rw [Apery.PlK, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hr
    rcases hr with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
    · have hj' := Finset.mem_Icc.mp hj
      constructor <;> omega
    · have hj' := Finset.mem_Icc.mp hj
      constructor <;> omega
  intro r hr s hs hrs _ hdvd
  have hr' := hbounds r hr
  have hs' := hbounds s hs
  have hpz : (2 : ℤ)*K < (p : ℤ)^2 := by exact_mod_cast hK
  have hlt : |r-s| < (p : ℤ)^2 := by rw [abs_lt]; constructor <;> omega
  exact hrs (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hdvd hlt))

/-- The usual p^2 > 40n+10 condition simultaneously supplies separation,
pole size and pullback degree for every permitted compact row product. -/
theorem full_GV_of_roots (n p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (M : Multiset ℤ) (hcard : M.card ≤ 17*n) (hlarge : 40*n+10 < p^2)
    (β : ℚ)
    (hβ : ∀ c : ZMod p, β ≤ ((if c = 0 then 5 else 0) +
      (M.filter fun γ : ℤ => (γ : ZMod p) = c).card +
      (M.filter fun γ : ℤ => (γ : ZMod p) = -c).card : ℕ) -
        (Apery.plc p (Apery.PlK (8*n)) c).card) :
    Apery.GV p (Apery.μX (8*n) (Apery.tpol M)) (β-4) := by
  exact Apery.μX_tpol_bound hp5 (8*n) M
    (sep_poles (8*n) p (by omega)) (by omega) (by omega) β hβ

/-- A finite, directly checkable route to the actual compact polynomial's
coefficient bound.  The remaining premises concern the chosen basis and its
root counts, rather than the functional's analytic action. -/
theorem F_GV_of_root_counts (n p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (E : Fin (6*n) → ℚ[X]) (hE : ∀ a, (E a).natDegree < 6*n)
    (hU : (coeffMatrix E).det = 1) (t : Fin (6*n) → ℚ)
    (M : Fin (6*n) → Fin (6*n) → Multiset ℤ)
    (hM : ∀ a b, Apery.tpol (M a b) = Family.D n ^ 5 * E a * E b)
    (hcard : ∀ a b, (M a b).card ≤ 17*n) (hlarge : 40*n+10 < p^2)
    (hβ : ∀ a b (c : ZMod p), (t a+t b)/2 ≤
      ((if c = 0 then 5 else 0) +
        ((M a b).filter fun γ : ℤ => (γ : ZMod p) = c).card +
        ((M a b).filter fun γ : ℤ => (γ : ZMod p) = -c).card : ℕ) -
      (Apery.plc p (Apery.PlK (8*n)) c).card) :
    Apery.GV p (Family.F n)
      ((padicValRat p (Family.scale n) : ℚ) + (∑ a, t a) - 24*n) := by
  apply F_GV_of_full_entries n p E hE hU t
  intro a b
  have h := full_GV_of_roots n p hp5 (M a b) (hcard a b) hlarge
    ((t a+t b)/2) (hβ a b)
  rwa [hM a b] at h

/-- This specialization replaces the analytic all-disk step by the existing
generic pullback theorem.  The numerator identification and the finite class
count inequalities remain explicit; they are not endpoint assumptions. -/
theorem reducedMu_GV_of_roots (n p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (P : ℚ[X]) (M : Multiset ℤ)
    (hM : Apery.tpol M = Family.D n ^ 5 * P)
    (hsep : Apery.Sep p (Apery.PlK (8*n)))
    (hK : 8*n < p^2) (hdeg : 5 + 2*M.card - 2*(8*n) + 1 < p^2)
    (β : ℚ)
    (hβ : ∀ c : ZMod p, β ≤ ((if c = 0 then 5 else 0) +
      (M.filter fun γ : ℤ => (γ : ZMod p) = c).card +
      (M.filter fun γ : ℤ => (γ : ZMod p) = -c).card : ℕ) -
        (Apery.plc p (Apery.PlK (8*n)) c).card) :
    Apery.GV p (reducedMu n (Family.D n ^ 4 * P)) (β - 4) := by
  have h := Apery.μX_tpol_bound hp5 (8*n) M hsep hK hdeg β hβ
  rw [hM, muX_D_five] at h
  exact h

end KTheta.NormMiddle
