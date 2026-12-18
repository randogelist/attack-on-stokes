import FDSN_OZDI_TRANSFER.PreLean.Framework.AHVRMomentAdapter

/-!
# Finite moment-to-P-gradient interchange

The P-gradient reconstruction is split into two independently auditable
obligations:
1. a pointwise summand identity, carrying the Real.log/Complex.log,
   integer-shift and predecessor-index conversions;
2. finite-sum / tsum interchange, justified by the finite support P.vars
   and absolute convergence of the principal moments.

Neither obligation is identified with relation-sensitive moment
annihilation. This module only reconstructs the arithmetic transform.
-/

noncomputable section

namespace FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment

open CX01OZDI
open FDSNOZDIPrimeLift

/-- The nth L-series summand of the principal logarithmic moment. -/
def principalMomentTerm (r : ℕ) (s : ℂ) (n : ℕ) : ℂ :=
  LSeries.term
    (fun j => Complex.log (j : ℂ) ^ r *
      (ArithmeticFunction.vonMangoldt j : ℂ)) s n

/-- Single-coordinate arithmetic identity. It isolates every
conversion needed before summing over the finite support of P:
  (-1)^m * (Complex.log p)^m = (-Real.log p)^m,
  p^(s+2k+3) = p^s * p^(2k+3),
  and (p-1)+1=p.
The zero-index case is handled separately by the L-series zero term. -/
def PGradientSingleRowTermIdentity : Prop :=
  ∀ (i : Index) (s : ℂ) (n : ℕ),
    ((-1 : ℂ) ^ i.2) *
      principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n =
    LSeries.term
      (fun j =>
        ((-Real.log ((j : ℝ) + 1)) ^ i.2 : ℝ) /
          (((j : ℂ) + 1) ^ (2 * i.1 + 3))) s n

/-- Finite polynomial-gradient summand identity, obtained by distributing
the single-coordinate identity over the finite support P.vars. -/
def PGradientPointwiseTermIdentity : Prop :=
  ∀ P : Poly, ∀ s : ℂ, ∀ n : ℕ,
    (∑ i ∈ P.vars,
      gradient P i * ((-1 : ℂ) ^ i.2) *
        principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n) =
    LSeries.term
      (fun j => (ArithmeticFunction.vonMangoldt j : ℂ) *
        coefficient P (j - 1)) s n

/-- The finite polynomial identity is a formal consequence of the
single-coordinate log/power/index identity and the definition of the
P-gradient coefficient. -/
theorem pointwiseIdentity_of_singleRowIdentity
    (hSingle : PGradientSingleRowTermIdentity) :
    PGradientPointwiseTermIdentity := by
  intro P s n
  by_cases hn : n = 0
  · subst n
    simp [principalMomentTerm]
  · have hpred : n - 1 + 1 = n := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)
    have hterm :
        (∑ i ∈ P.vars,
          gradient P i * ((-1 : ℂ) ^ i.2) *
            principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n) =
        ∑ i ∈ P.vars,
          LSeries.term
            (fun j => gradient P i *
              (((-Real.log ((j : ℝ) + 1)) ^ i.2 : ℝ) /
                (((j : ℂ) + 1) ^ (2 * i.1 + 3)))) s n := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← LSeries.term_const_mul]
      congr 1
      funext j
      exact hSingle i s j
    rw [hterm]
    rw [← LSeries.term_sum]
    congr 1
    funext j
    simp only [CX01OZDI.coefficient]
    rw [Finset.mul_sum]
    simp [mul_comm, mul_left_comm, mul_assoc]

/-- The only Fubini obligation: move a finite sum over P.vars through
the principal moment series. This is the standard finite-family tsum
interchange, whose proof uses the individual absolute summability
provided by the AHVR moment theorem. -/
def PGradientFiniteMomentFubini : Prop :=
  ∀ P : Poly, ∀ s : ℂ, 1 < s.re →
    (∑ i ∈ P.vars,
      gradient P i * ((-1 : ℂ) ^ i.2) *
        (∑' n : ℕ, principalMomentTerm i.2
          (s + (2 * i.1 + 3 : ℕ)) n)) =
    ∑' n : ℕ,
      (∑ i ∈ P.vars,
        gradient P i * ((-1 : ℂ) ^ i.2) *
          principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n)

/-- The AHVR moment identity plus finite Fubini gives the exact
finite-moment interchange used by the P-gradient reconstruction. -/
theorem finiteMomentInterchange_of_fubini
    (D : PrincipalAHVRMomentData)
    (hFubini : PGradientFiniteMomentFubini) :
    PGradientFiniteMomentInterchange D := by
  intro P s hs
  have hshift (i : Index) :
      1 < (s + (2 * i.1 + 3 : ℕ)).re := by
    rw [Complex.add_re]
    have hnonneg : 0 ≤ ((2 * i.1 + 3 : ℕ) : ℂ).re := by positivity
    linarith
  have hmoment :
      (∑ i ∈ P.vars,
        gradient P i * ((-1 : ℂ) ^ i.2) *
          D.moment i.2 (s + (2 * i.1 + 3 : ℕ))) =
      ∑ i ∈ P.vars,
        gradient P i * ((-1 : ℂ) ^ i.2) *
          (∑' n : ℕ,
            principalMomentTerm i.2 (s + (2 * i.1 + 3 : ℕ)) n) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [D.moment_eq_dirichlet i.2 (s + (2 * i.1 + 3 : ℕ)) (hshift i)]
    rfl
  rw [hmoment]
  exact hFubini P s hs

/-- Once the pointwise term identity, the AHVR moment identity and
finite Fubini are supplied, the finite moment combination is exactly
the P-gradient von-Mangoldt Dirichlet transform. -/
theorem pGradientMomentReconstruction_of_finite_interchange
    (D : PrincipalAHVRMomentData)
    (hPointwise : PGradientPointwiseTermIdentity)
    (hFubini : PGradientFiniteMomentFubini) :
    PGradientMomentReconstruction D := by
  intro P s hs
  have hInterchange :=
    finiteMomentInterchange_of_fubini D hFubini
  rw [hInterchange P s hs]
  rw [pGradientVonMangoldtTransform]
  apply tsum_congr
  intro n
  exact hPointwise P s n

#check principalMomentTerm
#check PGradientPointwiseTermIdentity
#check PGradientFiniteMomentFubini
#check finiteMomentInterchange_of_fubini
#check PGradientFiniteMomentInterchange
#check pGradientMomentReconstruction_of_finite_interchange

#print axioms pGradientMomentReconstruction_of_finite_interchange

end FDSNOZDITransfer.PreLean.AnalyticalArithmeticClosure.AHVRMoment
