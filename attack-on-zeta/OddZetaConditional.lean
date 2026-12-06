import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Odd zeta irrationality: conditional HVR / GP / AHVRPNT receiver

This module proves the logical contradiction from explicitly supplied
phase, analytic/Jensen and mixed HVR providers. The analytical providers
are NOT proved here. No global research axioms or sorry are introduced.
The conclusion concerns Mathlib's actual Riemann zeta function.
-/

noncomputable section

open MeasureTheory

namespace AttackOnZeta

/-- The actual real odd zeta value, not an abstract replacement. -/
def oddZeta (k : ℕ) : ℝ :=
  (riemannZeta ((2 * k + 1 : ℕ) : ℂ)).re

def determinantOrder (m : ℕ) : ℕ := 2 ^ m

def clearingScale (m : ℕ) : ℕ := (Nat.sqrt m).factorial

def harmonic (w n : ℕ) : ℚ :=
  (Finset.range n).sum (fun j => 1 / (((j + 1 : ℕ) : ℚ) ^ w))

/-- The affine Hankel determinant at rational arguments. -/
def momentDet (w n : ℕ) (X : ℚ) : ℚ :=
  Matrix.det (fun i j : Fin (n + 1) =>
    X - harmonic w (i.val + j.val))

/-- Difference quotient equals the derivative when momentDet is affine.
The nonzero slope and approximation properties are separate inputs. -/
def determinantRoot (w n : ℕ) : ℚ :=
  -(momentDet w n 0) / (momentDet w n 1 - momentDet w n 0)

def phase (a : ℕ → ℤ) (p : ℕ → ℕ) (m : ℕ) : ℝ :=
  (a m : ℝ) / (p m : ℝ)

/-- Actual determinant and controlled-conductor phase interface.
The elementary factorial clearing and asymptotic rounding estimate are
exposed as providers rather than silently assumed proved in this file. -/
structure PhaseData (k : ℕ) where
  modulus : ℕ → ℕ
  numerator : ℕ → ℤ
  prime : ∀ m, Nat.Prime (modulus m)
  conductorLower : ∀ m : ℕ, 0 < m →
    determinantOrder m ^ (4 * k) < modulus m
  conductorUpper : ∀ m : ℕ, 0 < m →
    modulus m < 2 * determinantOrder m ^ (4 * k)
  nonprincipal : ∀ m, ¬ ((modulus m : ℕ) : ℤ) ∣ numerator m
  slopeNonzero : ∀ m,
    momentDet (2 * k + 1) (determinantOrder m) 1 -
      momentDet (2 * k + 1) (determinantOrder m) 0 ≠ 0
  determinantBelow : ∀ m,
    (determinantRoot (2 * k + 1) (determinantOrder m) : ℝ) < oddZeta k
  rounding : ∀ m,
    0 ≤ (clearingScale m : ℝ) *
      (determinantRoot (2 * k + 1) (determinantOrder m) : ℝ) -
        phase numerator modulus m ∧
    (clearingScale m : ℝ) *
      (determinantRoot (2 * k + 1) (determinantOrder m) : ℝ) -
        phase numerator modulus m ≤ 2 / (modulus m : ℝ)
  clearing : ∀ q : ℚ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ z : ℤ, (clearingScale m : ℝ) * (q : ℝ) = (z : ℝ)
  phaseError : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    |phase numerator modulus m - (clearingScale m : ℝ) * oddZeta k| ≤
      Real.rpow (modulus m : ℝ) (-1 + ε)

/-- Cofinally small distance to an integer, with the full eventual quantifier
needed in the Jensen obstruction. -/
def NearPrincipal {k : ℕ} (P : PhaseData k) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ z : ℤ, |phase P.numerator P.modulus m - (z : ℝ)| ≤
      Real.rpow (P.modulus m : ℝ) (-1 + ε)

theorem nearPrincipal_of_not_irrational {k : ℕ} (P : PhaseData k)
    (h : ¬ Irrational (oddZeta k)) : NearPrincipal P := by
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  intro ε hε
  obtain ⟨M, hM⟩ := P.clearing q
  obtain ⟨N, hN⟩ := P.phaseError ε hε
  refine ⟨max M N, ?_⟩
  intro m hm
  obtain ⟨z, hz⟩ := hM m (le_trans (le_max_left M N) hm)
  refine ⟨z, ?_⟩
  have he := hN m (le_trans (le_max_right M N) hm)
  rw [hq, hz] at he
  exact he

def circlePoint (θ : ℝ) : ℂ :=
  1 + (1 / 4 : ℂ) * Complex.exp (Complex.I * (θ : ℂ))

def circleTrace (R : ℂ → ℂ) (θ : ℝ) : ℂ := R (circlePoint θ)

def circleEnergy (f : ℝ → ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f θ‖ ^ 2)

def circleNorm (f : ℝ → ℂ) : ℝ := Real.sqrt (circleEnergy f)

/-- The exact prime-power readout for Re(s)>1.
The +1/(p-1)/(s-1) term removes the principal residue for a nonzero phase
at prime modulus p. Indices start at 1 to avoid a zero base. -/
def primeReadout {k : ℕ} (P : PhaseData k) (m : ℕ) (s : ℂ) : ℂ :=
  (∑' ell : ℕ,
    ((ArithmeticFunction.vonMangoldt (ell + 1) : ℝ) : ℂ) *
      Complex.exp
        (2 * (Real.pi : ℂ) * Complex.I *
          (phase P.numerator P.modulus m : ℂ) * ((ell + 1 : ℕ) : ℂ)) /
      (((ell + 1 : ℕ) : ℂ) ^ s)) +
    1 / (((P.modulus m : ℕ) : ℂ) - 1) / (s - 1)

/-- GRH/AHVRPNT/QQRH analytic provider, specified by its readout and domain.
No claim that the historical project endpoints construct it is made. -/
structure CircleRealization {k : ℕ} (P : PhaseData k) where
  regularized : ℕ → ℂ → ℂ
  readout : ∀ m s, 1 < s.re → regularized m s = primeReadout P m s
  holomorphic : ∀ m, AnalyticOnNhd ℂ (regularized m)
    {s : ℂ | ‖s - 1‖ ≤ (1 / 4 : ℝ)}

def mixedEnergy {k : ℕ} {P : PhaseData k} (C : CircleRealization P)
    (m : ℕ) : ℝ :=
  circleEnergy (circleTrace (C.regularized m))

/-- Rate for log(1 + sqrt(E_m)) / m:
(1/(2*pi)) * log(p_m)/m = 2*k*log(2)/pi.
For k=3 this is 6*log(2)/pi. -/
def jensenRate (k : ℕ) : ℝ := 2 * (k : ℝ) * Real.log 2 / Real.pi

theorem jensenRate_pos {k : ℕ} (hk : 1 ≤ k) : 0 < jensenRate k := by
  have hk' : 0 < (k : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hk)
  unfold jensenRate
  exact div_pos (mul_pos (mul_pos (by norm_num) hk')
    (Real.log_pos (by norm_num))) Real.pi_pos

/-- ADMITTED quantitative analytic step: near-principal phases force
eventual positive energy growth. This states the Jensen inequality at
every strict rate below the paper constant; it is not proved in this
receiver and does not mention rationality or irrationality. -/
def JensenInput {k : ℕ} (P : PhaseData k) (C : CircleRealization P) : Prop :=
  NearPrincipal P → ∀ c : ℝ, 0 < c → c < jensenRate k →
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      c * (m : ℝ) ≤ Real.log (1 + Real.sqrt (mixedEnergy C m))

/-- Historical HVR-style mixed cell and packet growth, with the exact
single-cell circle readout. The actual historical construction is open. -/
structure HVRMixedPacket {k : ℕ} {P : PhaseData k}
    (C : CircleRealization P) where
  cell : ℕ → ℕ → ℝ → ℂ
  continuousCell : ∀ m j, Continuous (cell m j)
  cellReadout : ∀ m, cell m 0 = circleTrace (C.regularized m)
  cofinalGrowth : ∀ ε : ℝ, 0 < ε → ∀ M : ℕ, ∃ m : ℕ, M ≤ m ∧
    Real.log (1 + (Finset.range (m + 1)).sum
      (fun j => circleNorm (cell m j))) ≤ ε * (m : ℝ)

def packetVariation {k : ℕ} {P : PhaseData k} {C : CircleRealization P}
    (H : HVRMixedPacket C) (m : ℕ) : ℝ :=
  (Finset.range (m + 1)).sum (fun j => circleNorm (H.cell m j))

theorem mixedCell_le_variation {k : ℕ} {P : PhaseData k}
    {C : CircleRealization P} (H : HVRMixedPacket C) (m : ℕ) :
    Real.sqrt (mixedEnergy C m) ≤ packetVariation H m := by
  change circleNorm (circleTrace (C.regularized m)) ≤ packetVariation H m
  rw [← H.cellReadout m]
  unfold packetVariation
  exact Finset.single_le_sum
    (f := fun j : ℕ => circleNorm (H.cell m j))
    (fun j _ => Real.sqrt_nonneg (circleEnergy (H.cell m j)))
    (Finset.mem_range.mpr (Nat.zero_lt_succ m))

/-- The conditional receiver proves the contradiction, not the providers. -/
theorem HVR_GP_AHVRPNT_ODD_ZETA_IRRATIONALITY {k : ℕ} (hk : 1 ≤ k)
    (P : PhaseData k) (C : CircleRealization P)
    (J : JensenInput P C) (H : HVRMixedPacket C) :
    Irrational (oddZeta k) := by
  classical
  by_contra hn
  let c : ℝ := jensenRate k / 2
  have hc : 0 < c := half_pos (jensenRate_pos hk)
  have hcr : c < jensenRate k := half_lt_self (jensenRate_pos hk)
  obtain ⟨M, hM⟩ := J (nearPrincipal_of_not_irrational P hn) c hc hcr
  obtain ⟨m, hm, hs⟩ := H.cofinalGrowth (c / 2) (half_pos hc) (max M 1)
  have hmM : M ≤ m := le_trans (le_max_left M 1) hm
  have hm1 : 1 ≤ m := le_trans (le_max_right M 1) hm
  have hmpos : 0 < (m : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm1)
  have hbig := hM m hmM
  have hcell := mixedCell_le_variation H m
  have hlog : Real.log (1 + Real.sqrt (mixedEnergy C m)) ≤
      Real.log (1 + packetVariation H m) :=
    Real.log_le_log
      (add_pos_of_pos_of_nonneg zero_lt_one (Real.sqrt_nonneg _))
      (add_le_add (le_refl (1 : ℝ)) hcell)
  change Real.log (1 + packetVariation H m) ≤ (c / 2) * (m : ℝ) at hs
  have hlt : (c / 2) * (m : ℝ) < c * (m : ℝ) :=
    mul_lt_mul_of_pos_right (half_lt_self hc) hmpos
  exact (not_lt_of_ge (le_trans (le_trans hbig hlog) hs)) hlt

/-- The quantified conditional conclusion needs a compatible provider
family for each k >= 1. No uniformity across weights is assumed. -/
theorem HVR_GP_AHVRPNT_ALL_ODD_ZETA_IRRATIONALITY
    (inputs : ∀ k : ℕ, 1 ≤ k →
      ∃ P : PhaseData k, ∃ C : CircleRealization P,
        JensenInput P C ∧ Nonempty (HVRMixedPacket C)) :
    ∀ k : ℕ, 1 ≤ k → Irrational (oddZeta k) := by
  intro k hk
  obtain ⟨P, C, J, ⟨H⟩⟩ := inputs k hk
  exact HVR_GP_AHVRPNT_ODD_ZETA_IRRATIONALITY hk P C J H

theorem HVR_GP_AHVRPNT_ZETA7_IRRATIONALITY
    (P : PhaseData 3) (C : CircleRealization P)
    (J : JensenInput P C) (H : HVRMixedPacket C) :
    Irrational (oddZeta 3) :=
  HVR_GP_AHVRPNT_ODD_ZETA_IRRATIONALITY (by decide) P C J H

end AttackOnZeta
