import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Push
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Irrationality operator: exact integer-form certificate

Prepared source only. The analytic tail provider for the full lacunary
family is explicit, not admitted as an axiom or a completed theorem.
-/

namespace IrrationalityOperator

/-- Arbitrarily small strictly positive integer linear forms in x. -/
def PositiveCertificate (x : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ p q : ℤ, 0 < (q : ℝ) * x - (p : ℝ) ∧
      (q : ℝ) * x - (p : ℝ) < ε

theorem irrational_of_positiveCertificate {x : ℝ}
    (hforms : PositiveCertificate x) : Irrational x := by
  rw [irrational_iff_ne_rational]
  intro a b hb hx
  have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  have hb2 : 0 < (b : ℝ)^2 := by positivity
  obtain ⟨p, q, hpos, hsmall⟩ :=
    hforms (1 / (b : ℝ)^2) (one_div_pos.mpr hb2)
  have heq : (b : ℝ) * x = (a : ℝ) := by
    rw [hx]
    field_simp [hbR] <;> ring
  have hcast : ((b * (q * a - p * b) : ℤ) : ℝ) =
      (b : ℝ)^2 * ((q : ℝ) * x - (p : ℝ)) := by
    push_cast
    calc
      _ = (b : ℝ) * ((q : ℝ) * ((b : ℝ) * x) -
          (p : ℝ) * (b : ℝ)) := by rw [heq]
      _ = _ := by ring
  have hposR : 0 < ((b * (q * a - p * b) : ℤ) : ℝ) := by
    rw [hcast]
    exact mul_pos hb2 hpos
  have hltR : ((b * (q * a - p * b) : ℤ) : ℝ) < 1 := by
    rw [hcast, mul_comm]
    exact (lt_div_iff₀ hb2).mp hsmall
  have hpZ : 0 < b * (q * a - p * b) := by exact_mod_cast hposR
  have hlZ : b * (q * a - p * b) < 1 := by exact_mod_cast hltR
  omega

/-- Denominator product of the first n rational summands. -/
def denominator (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => denominator B n * B n

/-- Numerator corresponding to the unreduced denominator product. -/
def numerator (A B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => numerator A B n * B n + A n * denominator B n

/-- The first n rational summands, evaluated in the real numbers. -/
noncomputable def partialSum (A B : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => partialSum A B n + (A n : ℝ) / (B n : ℝ)

theorem denominator_pos (B : ℕ → ℕ) (hB : ∀ n, 0 < B n)
    (n : ℕ) : 0 < denominator B n := by
  induction n with
  | zero => simp [denominator]
  | succ n ih =>
    exact Nat.mul_pos ih (hB n)

theorem exact_denominator_clearing (A B : ℕ → ℕ)
    (hB : ∀ n, 0 < B n) (n : ℕ) :
    (denominator B n : ℝ) * partialSum A B n = (numerator A B n : ℝ) := by
  induction n with
  | zero => simp [denominator, numerator, partialSum]
  | succ n ih =>
    have hn : (B n : ℝ) ≠ 0 := by
      exact_mod_cast (ne_of_gt (hB n))
    simp only [denominator, numerator, partialSum, Nat.cast_mul, Nat.cast_add]
    calc
      _ = (B n : ℝ) * ((denominator B n : ℝ) * partialSum A B n) +
          (A n : ℝ) * (denominator B n : ℝ) := by
            field_simp [hn] <;> ring
      _ = _ := by rw [ih]; ring

/-- General family certificate: arithmetic clearing is proved above;
the positive small-tail bound is the only external analytic input. -/
theorem irrational_of_cleared_tail (A B : ℕ → ℕ) (x : ℝ)
    (hB : ∀ n, 0 < B n)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      0 < x - partialSum A B n ∧
      (denominator B n : ℝ) * (x - partialSum A B n) < ε) :
    Irrational x := by
  apply irrational_of_positiveCertificate
  intro ε hε
  obtain ⟨n, hpos, hsmall⟩ := hTail ε hε
  refine ⟨(numerator A B n : ℤ), (denominator B n : ℤ), ?_⟩
  have hden : 0 < (denominator B n : ℝ) := by
    exact_mod_cast (denominator_pos B hB n)
  have heq : (((denominator B n : ℤ) : ℝ) * x -
      ((numerator A B n : ℤ) : ℝ)) =
      (denominator B n : ℝ) * (x - partialSum A B n) := by
    push_cast
    rw [mul_sub, exact_denominator_clearing A B hB n]
  rw [heq]
  exact ⟨mul_pos hden hpos, hsmall⟩

def lacunaryNumerator (e : ℕ) (w : ℕ → ℕ) (j : ℕ) : ℕ :=
  e * w j

def lacunaryDenominator (b d c e j : ℕ) : ℕ :=
  e * b^(d^j) + c

/-- Actual spectral trace series with rational parameter z = c/e. -/
noncomputable def hvrValue (b d c e : ℕ) (w : ℕ → ℕ) : ℝ :=
  ∑' j : ℕ, (lacunaryNumerator e w j : ℝ) /
    (lacunaryDenominator b d c e j : ℝ)

/-- First formal bridge for the explicit lacunary family. The on-paper
subexponential multiplicity bound implies hTail; that implication is a
separate formalization target. No arbitrary-series irrationality claimed. -/
theorem HVR_LACUNARY_FAMILY_IRRATIONALITY_of_tail
    (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 0 < b) (he : 0 < e)
    (hTail : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      0 < hvrValue b d c e w -
        partialSum (lacunaryNumerator e w) (lacunaryDenominator b d c e) n ∧
      (denominator (lacunaryDenominator b d c e) n : ℝ) *
        (hvrValue b d c e w -
          partialSum (lacunaryNumerator e w) (lacunaryDenominator b d c e) n) < ε) :
    Irrational (hvrValue b d c e w) := by
  apply irrational_of_cleared_tail (lacunaryNumerator e w)
    (lacunaryDenominator b d c e) (hvrValue b d c e w)
  · intro j
    unfold lacunaryDenominator
    have hp : 0 < b^(d^j) := by positivity
    have hm : 0 < e * b^(d^j) := Nat.mul_pos he hp
    omega
  · exact hTail


/-! ## Full conditional family assembly

The four analytic inputs below are explicit theorem premises.
The support criterion, positivity of the actual series tail, finite-support
rationality, and the conversion to integer certificates are proved.
-/

open Filter Topology BigOperators

/-- Subexponential multiplicity growth at the scale d^j. -/
def SubexponentialMultiplicity (d : ℕ) (w : ℕ → ℕ) : Prop :=
  Tendsto (fun j : ℕ => Real.log (1 + (w j : ℝ)) / (d : ℝ)^j)
    atTop (𝓝 0)

/-- Cofinal positive multiplicities. -/
def InfiniteSupport (w : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧ 0 < w j

/-- The j-th actual HVR summand at the rational parameter c/e. -/
noncomputable def hvrTerm (b d c e : ℕ) (w : ℕ → ℕ) (j : ℕ) : ℝ :=
  (lacunaryNumerator e w j : ℝ) / (lacunaryDenominator b d c e j : ℝ)

/-- The first n summands as a finite sum. -/
theorem partialSum_eq_sum (A B : ℕ → ℕ) (n : ℕ) :
    partialSum A B n = ∑ j ∈ Finset.range n, (A j : ℝ) / (B j : ℝ) := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih => rw [partialSum, Finset.sum_range_succ, ih]

theorem lacunaryDenominator_pos (b d c e : ℕ)
    (hb : 0 < b) (he : 0 < e) (j : ℕ) :
    0 < lacunaryDenominator b d c e j := by
  unfold lacunaryDenominator
  have hp : 0 < b^(d^j) := by positivity
  have hm : 0 < e * b^(d^j) := Nat.mul_pos he hp
  omega

/-- A summable nonnegative series with cofinal positive coefficients
has a strictly positive tail at every finite truncation. -/
theorem hvr_tail_pos (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 0 < b) (he : 0 < e)
    (hs : Summable (hvrTerm b d c e w)) (hinf : InfiniteSupport w)
    (n : ℕ) :
    0 < hvrValue b d c e w -
      partialSum (lacunaryNumerator e w) (lacunaryDenominator b d c e) n := by
  let f : ℕ → ℝ := hvrTerm b d c e w
  have hs' : Summable f := hs
  have ht : Summable (fun k : ℕ => f (k+n)) :=
    (summable_nat_add_iff n).2 hs'
  obtain ⟨j, hj, hw⟩ := hinf n
  have hnum : 0 < (lacunaryNumerator e w j : ℝ) := by
    exact_mod_cast (Nat.mul_pos he hw)
  have hden : 0 < (lacunaryDenominator b d c e j : ℝ) := by
    exact_mod_cast (lacunaryDenominator_pos b d c e hb he j)
  have hp : 0 < f j := div_pos hnum hden
  have hnonneg : ∀ k : ℕ, 0 ≤ f (k+n) := by
    intro k
    change 0 ≤ (lacunaryNumerator e w (k+n) : ℝ) /
      (lacunaryDenominator b d c e (k+n) : ℝ)
    positivity
  have hp' : 0 < f ((j-n)+n) := by
    simpa only [Nat.sub_add_cancel hj] using hp
  have hpt : 0 < ∑' k : ℕ, f (k+n) := ht.tsum_pos hnonneg (j-n) hp'
  have hsplit :
      partialSum (lacunaryNumerator e w) (lacunaryDenominator b d c e) n +
        (∑' k : ℕ, f (k+n)) = hvrValue b d c e w := by
    rw [partialSum_eq_sum]
    exact hs'.sum_add_tsum_nat_add n
  calc
    0 < ∑' k : ℕ, f (k+n) := hpt
    _ = hvrValue b d c e w -
        partialSum (lacunaryNumerator e w) (lacunaryDenominator b d c e) n := by
      rw [← hsplit]
      ring

/-- The finite-support direction needs no analytic envelope hypothesis. -/
theorem hvr_not_irrational_of_eventually_zero (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 0 < b) (he : 0 < e)
    (hz : ∃ n : ℕ, ∀ j : ℕ, n ≤ j → w j = 0) :
    ¬ Irrational (hvrValue b d c e w) := by
  obtain ⟨n, hzero⟩ := hz
  let A := lacunaryNumerator e w
  let B := lacunaryDenominator b d c e
  have hB : ∀ j, 0 < B j := lacunaryDenominator_pos b d c e hb he
  have hsum : hvrValue b d c e w = partialSum A B n := by
    unfold hvrValue
    rw [partialSum_eq_sum]
    apply tsum_eq_sum
    intro j hj
    have hj' : n ≤ j := le_of_not_gt (fun hlt => hj (Finset.mem_range.mpr hlt))
    simp [lacunaryNumerator, hzero j hj']
  have hnR : (denominator B n : ℝ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (denominator_pos B hB n))
  have hnZ : (denominator B n : ℤ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (denominator_pos B hB n))
  have heq : hvrValue b d c e w =
      (numerator A B n : ℝ) / (denominator B n : ℝ) := by
    rw [hsum]
    apply (eq_div_iff_mul_eq hnR).2
    rw [mul_comm, exact_denominator_clearing A B hB n]
  intro hi
  have hne := (irrational_iff_ne_rational _).mp hi
    (numerator A B n : ℤ) (denominator B n : ℤ) hnZ
  apply hne
  simpa using heq

/-- Explicit denominator envelope, written using exp/log to avoid
ambiguity between natural and real exponents. -/
noncomputable def denominatorEnvelope (b d c e n : ℕ) : ℝ :=
  ((e : ℝ) + (c : ℝ))^n *
    Real.exp ((((d : ℝ)^n - 1) / ((d : ℝ) - 1)) * Real.log (b : ℝ))

/-- Uniform tail envelope obtained from the multiplicity margin 1/4. -/
noncomputable def tailEnvelope (b d n : ℕ) : ℝ :=
  2 * Real.exp (-(3/4 : ℝ) * (d : ℝ)^n * Real.log (b : ℝ))

/-- Four explicit analytic obligations; no irrationality assertion is
contained in these inputs. The fourth uses a one-sided epsilon condition,
sufficient for convergence of the nonnegative product to zero. -/
structure LacunaryAnalyticInputs (b d c e : ℕ) (w : ℕ → ℕ) : Prop where
  ax01_summable : Summable (hvrTerm b d c e w)
  ax02_denominator_bound : ∀ n : ℕ,
    (denominator (lacunaryDenominator b d c e) n : ℝ) ≤
      denominatorEnvelope b d c e n
  ax03_tail_bound : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    hvrValue b d c e w -
      partialSum (lacunaryNumerator e w) (lacunaryDenominator b d c e) n ≤
      tailEnvelope b d n
  ax04_vanishing_product : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    denominatorEnvelope b d c e n * tailEnvelope b d n < ε

/-- Conditional actual-value family equivalence, with the finite
rational direction and infinite strict-tail direction both derived. -/
theorem hvr_irrational_iff_infinite_support
    (b d c e : ℕ) (w : ℕ → ℕ) (hb : 0 < b) (he : 0 < e)
    (inputs : LacunaryAnalyticInputs b d c e w) :
    Irrational (hvrValue b d c e w) ↔ InfiniteSupport w := by
  constructor
  · intro hi n
    by_contra hn
    have hz : ∀ j : ℕ, n ≤ j → w j = 0 := by
      intro j hj
      by_contra hj0
      exact hn ⟨j, hj, Nat.pos_of_ne_zero hj0⟩
    exact (hvr_not_irrational_of_eventually_zero b d c e w hb he ⟨n, hz⟩) hi
  · intro hinf
    apply HVR_LACUNARY_FAMILY_IRRATIONALITY_of_tail b d c e w hb he
    intro ε hε
    obtain ⟨N, hN⟩ := inputs.ax03_tail_bound
    obtain ⟨M, hM⟩ := inputs.ax04_vanishing_product ε hε
    let n := max N M
    have hp := hvr_tail_pos b d c e w hb he inputs.ax01_summable hinf n
    have hU : 0 ≤ denominatorEnvelope b d c e n := by
      have hd : 0 < (denominator (lacunaryDenominator b d c e) n : ℝ) := by
        exact_mod_cast (denominator_pos (lacunaryDenominator b d c e)
          (lacunaryDenominator_pos b d c e hb he) n)
      exact le_trans hd.le (inputs.ax02_denominator_bound n)
    have hbound := mul_le_mul (inputs.ax02_denominator_bound n)
      (hN n (le_max_left N M)) hp.le hU
    exact ⟨n, hp, lt_of_le_of_lt hbound (hM n (le_max_right N M))⟩

/-- The reusable analytic provider is exactly the on-paper growth-to-
envelopes implication, not a premise that any HVR value is irrational. -/
def LacunaryAnalyticProvider : Prop :=
  ∀ (b d c e : ℕ) (w : ℕ → ℕ), 2 ≤ b → 3 ≤ d → 0 < e →
    SubexponentialMultiplicity d w → LacunaryAnalyticInputs b d c e w

/-- Soft A-tier candidate: the full cofinal-support family theorem.
Only the explicitly declared analytic provider remains external. -/
theorem HVR_LACUNARY_FAMILY_IRRATIONALITY
    (provider : LacunaryAnalyticProvider)
    (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 2 ≤ b) (hd : 3 ≤ d) (he : 0 < e)
    (hg : SubexponentialMultiplicity d w) :
    Irrational (hvrValue b d c e w) ↔ InfiniteSupport w :=
  hvr_irrational_iff_infinite_support b d c e w (by omega) he
    (provider b d c e w hb hd he hg)

/-- The entire irrationality family is assembled from a single provider. -/
theorem HVR_LACUNARY_ALL_FAMILIES
    (provider : LacunaryAnalyticProvider) :
    ∀ (b d c e : ℕ) (w : ℕ → ℕ), 2 ≤ b → 3 ≤ d → 0 < e →
      SubexponentialMultiplicity d w →
      (Irrational (hvrValue b d c e w) ↔ InfiniteSupport w) :=
  HVR_LACUNARY_FAMILY_IRRATIONALITY provider

end IrrationalityOperator
