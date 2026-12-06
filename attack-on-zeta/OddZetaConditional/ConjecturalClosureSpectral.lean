import OddZetaConditional.ConjecturalClosureCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Exact rational spectral defects and conditional project transport

This module uses the normalized finite-moment content of the project's
SpectralProvider interface, over rational scalars. The canonical packet
is a single atom at the already defined canonical GP optimum. Its first
moment is that actual rational score, and its defect is one minus that
score.

The arithmetic anchor is equivalent to cofinal vanishing of this defect.
A separate two-sided numeric comparison can transport the assertion to
a specified family of finite packets. Neither that comparison nor donor
vanishing is asserted here. The irrationality converse is supplied only
through the explicit IrrationalityToCanonicalAdmission argument.

This module does not import the native Spine package, identify a native
PDE graph with the rational model, or assert trace/MMSM coverage.
PREPARED_SOURCE: static preparation only; no local Lean execution.
Spine interfaces and package dependencies were inspected at source
926f9d9a748fa7ed10087f834a2ff391873fc35b. The current work baseline is
53305836bc92a68b2f8bb0c1341a8a2545462ce8.
-/

set_option autoImplicit false

noncomputable section

namespace AttackOnZeta.ConjecturalClosureSpectral

open scoped BigOperators
open UniformAdjacentAdmission UniformAdjacentSaturation
open ConjectureZetaOddGPAttachment ConjecturalClosureCore

/-- Rational probability packet with spectral nodes in the unit interval.
The first moment is computed from its actual nodes and weights. -/
structure RationalSpectralPacket where
  size : ℕ
  node : Fin size → ℚ
  weight : Fin size → ℚ
  node_nonneg : ∀ i, 0 ≤ node i
  node_le_one : ∀ i, node i ≤ 1
  weight_nonneg : ∀ i, 0 ≤ weight i
  mass_normalization : (∑ i, weight i) = 1

namespace RationalSpectralPacket

def firstMoment (p : RationalSpectralPacket) : ℚ :=
  ∑ i, p.node i * p.weight i

def defect (p : RationalSpectralPacket) : ℚ :=
  ∑ i, (1 - p.node i) * p.weight i

theorem defect_eq_one_sub_firstMoment (p : RationalSpectralPacket) :
    p.defect = 1 - p.firstMoment := by
  simp only [defect, firstMoment, sub_mul, one_mul,
    Finset.sum_sub_distrib, p.mass_normalization]

theorem firstMoment_nonneg (p : RationalSpectralPacket) :
    0 ≤ p.firstMoment :=
  Finset.sum_nonneg (fun i _ =>
    mul_nonneg (p.node_nonneg i) (p.weight_nonneg i))

theorem firstMoment_le_one (p : RationalSpectralPacket) :
    p.firstMoment ≤ 1 := by
  calc
    p.firstMoment ≤ ∑ i, p.weight i := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (p.node_le_one i) (p.weight_nonneg i)
    _ = 1 := p.mass_normalization

theorem defect_nonneg (p : RationalSpectralPacket) :
    0 ≤ p.defect := by
  rw [defect_eq_one_sub_firstMoment]
  exact sub_nonneg.mpr p.firstMoment_le_one

/-- The unit-residual version of the actual finite hot-mass calculation.
It proves a positive floor; it does not assert saturation at one. -/
theorem hotMass_floor (p : RationalSpectralPacket)
    (delta theta : ℚ) (hdelta : 0 ≤ delta)
    (hot : Finset (Fin p.size))
    (hnode : ∀ i ∈ hot, delta ≤ p.node i)
    (hweight : theta ≤ ∑ i ∈ hot, p.weight i) :
    delta * theta ≤ p.firstMoment := by
  classical
  calc
    delta * theta ≤ delta * (∑ i ∈ hot, p.weight i) :=
      mul_le_mul_of_nonneg_left hweight hdelta
    _ = ∑ i ∈ hot, delta * p.weight i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ hot, p.node i * p.weight i :=
      Finset.sum_le_sum (fun i hi =>
        mul_le_mul_of_nonneg_right (hnode i hi) (p.weight_nonneg i))
    _ ≤ ∑ i, p.node i * p.weight i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ hot)
        (fun i _ _ => mul_nonneg (p.node_nonneg i) (p.weight_nonneg i))
    _ = p.firstMoment := rfl

end RationalSpectralPacket

theorem canonicalCost_pos (k : ℕ) (hk : 1 ≤ k) (J n : ℕ) :
    0 < cost (OddZetaEulerHankel.hankelRoot k) J n :=
  ConjectureZetaOdd.StructuralProviders.cost_pos
    OddZetaUniformStructuralClosure.canonicalStructuralProviders k hk J n

/-- The one-atom packet calibrated to the actual canonical GP optimum. -/
def canonicalPacket (k : ℕ) (hk : 1 ≤ k) (J n : ℕ) :
    RationalSpectralPacket where
  size := 1
  node := fun _ => score (OddZetaEulerHankel.hankelRoot k) J n
  weight := fun _ => 1
  node_nonneg := fun _ =>
    (score_bounds _ J n (canonicalCost_pos k hk J n)).1.le
  node_le_one := fun _ =>
    (score_bounds _ J n (canonicalCost_pos k hk J n)).2.le
  weight_nonneg := fun _ => by norm_num
  mass_normalization := by simp

def canonicalDefect (k J n : ℕ) : ℚ :=
  1 - score (OddZetaEulerHankel.hankelRoot k) J n

theorem canonicalPacket_firstMoment (k : ℕ) (hk : 1 ≤ k) (J n : ℕ) :
    (canonicalPacket k hk J n).firstMoment =
      score (OddZetaEulerHankel.hankelRoot k) J n := by
  simp [RationalSpectralPacket.firstMoment, canonicalPacket]

theorem canonicalPacket_defect (k : ℕ) (hk : 1 ≤ k) (J n : ℕ) :
    (canonicalPacket k hk J n).defect = canonicalDefect k J n := by
  rw [RationalSpectralPacket.defect_eq_one_sub_firstMoment,
    canonicalPacket_firstMoment]
  rfl

theorem canonicalDefect_pos (k : ℕ) (hk : 1 ≤ k) (J n : ℕ) :
    0 < canonicalDefect k J n :=
  sub_pos.mpr (score_bounds _ J n (canonicalCost_pos k hk J n)).2

/-- Exact finite threshold: the spectral defect is below 1/(B+1). -/
theorem adjacentCheck_iff_canonicalDefect
    (k : ℕ) (hk : 1 ≤ k) (B J n : ℕ) :
    AdjacentCheck (OddZetaEulerHankel.hankelRoot k) B J n ↔
      canonicalDefect k J n < 1 / ((B : ℚ) + 1) := by
  have hd : (B : ℚ) + 1 ≠ 0 := by positivity
  have hsplit : (B : ℚ) / ((B : ℚ) + 1) +
      1 / ((B : ℚ) + 1) = 1 := by
    field_simp [hd] <;> ring
  have he := adjacentCheck_iff_scoreCheck
    (OddZetaEulerHankel.hankelRoot k) B J n
    (canonicalCost_pos k hk J n).le
  constructor
  · intro h
    have hs : (B : ℚ) / ((B : ℚ) + 1) <
        score (OddZetaEulerHankel.hankelRoot k) J n := he.mp h
    unfold canonicalDefect
    linarith only [hs, hsplit]
  · intro h
    apply he.mpr
    change (B : ℚ) / ((B : ℚ) + 1) <
      score (OddZetaEulerHankel.hankelRoot k) J n
    unfold canonicalDefect at h
    linarith only [h, hsplit]

/-- Cofinal vanishing is required separately for each odd weight. -/
def UniformCanonicalSpectralDefectNull : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ epsilon : ℚ, 0 < epsilon →
    ∃ J n : ℕ, canonicalDefect k J n < epsilon

theorem CONJECTURE_ZETA_ODD_IFF_UNIFORM_SPECTRAL_DEFECT_NULL :
    CONJECTURE_ZETA_ODD ↔ UniformCanonicalSpectralDefectNull := by
  constructor
  · intro h k hk epsilon hepsilon
    obtain ⟨B, hB⟩ := exists_nat_gt (1 / epsilon)
    have hBQ : (0 : ℚ) < (B : ℚ) :=
      (one_div_pos.mpr hepsilon).trans hB
    have hBN : 1 ≤ B := by
      have hp : 0 < B := by exact_mod_cast hBQ
      omega
    obtain ⟨J, n, hc⟩ := h k hk B hBN
    have hd := (adjacentCheck_iff_canonicalDefect k hk B J n).mp hc
    have hden : (0 : ℚ) < (B : ℚ) + 1 := by positivity
    have hsmall : 1 / ((B : ℚ) + 1) < epsilon := by
      apply (div_lt_iff₀ hden).mpr
      have hprod : (1 : ℚ) < (B : ℚ) * epsilon :=
        (div_lt_iff₀ hepsilon).mp hB
      nlinarith only [hprod, hepsilon]
    exact ⟨J, n, hd.trans hsmall⟩
  · intro h k hk B _
    have hepsilon : (0 : ℚ) < 1 / ((B : ℚ) + 1) := by positivity
    obtain ⟨J, n, hd⟩ := h k hk (1 / ((B : ℚ) + 1)) hepsilon
    exact ⟨J, n, (adjacentCheck_iff_canonicalDefect k hk B J n).mpr hd⟩

theorem UNIFORM_GP_ADMISSION_IFF_SPECTRAL_DEFECT_NULL :
    UniformCanonicalGPAdmission ↔ UniformCanonicalSpectralDefectNull :=
  ConjectureZetaOddGPAttachment.CONJECTURE_ZETA_ODD_IFF_UNIFORM_CANONICAL_GP_ADMISSION.symm.trans
    CONJECTURE_ZETA_ODD_IFF_UNIFORM_SPECTRAL_DEFECT_NULL

theorem ALL_ODD_ZETA_IRRATIONAL_IFF_UNIFORM_SPECTRAL_DEFECT_NULL
    (hcomplete : IrrationalityToCanonicalAdmission) :
    AllOddZetaIrrational ↔ UniformCanonicalSpectralDefectNull :=
  (ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD hcomplete).trans
    CONJECTURE_ZETA_ODD_IFF_UNIFORM_SPECTRAL_DEFECT_NULL

/-- A specified donor packet family, with each moment calculated from
its own finite nodes and weights. This predicate contains no zeta claim. -/
def UniformDonorDefectNull (P : ℕ → ℕ → RationalSpectralPacket) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ epsilon : ℚ, 0 < epsilon →
    ∃ i : ℕ, (P k i).defect < epsilon

/-- OPEN transport hypothesis. Each direction compares actual finite
defect values with a positive weight-dependent constant. It supplies
neither donor vanishing nor native trace/coverage data. -/
structure CalibratedDefectTransport
    (P : ℕ → ℕ → RationalSpectralPacket) : Prop where
  toCanonical : ∀ k : ℕ, 1 ≤ k →
    ∃ C : ℚ, 0 < C ∧ ∀ i : ℕ, ∃ J n : ℕ,
      canonicalDefect k J n ≤ C * (P k i).defect
  toDonor : ∀ k : ℕ, 1 ≤ k →
    ∃ C : ℚ, 0 < C ∧ ∀ J n : ℕ, ∃ i : ℕ,
      (P k i).defect ≤ C * canonicalDefect k J n

/-- A stronger OPEN transport with prescribed finite depth maps.
The canonical depth is shift plus matrix dimension, J+n+1.
The maps are input data, not selected after observing a small defect. -/
structure BudgetedDefectTransport
    (P : ℕ → ℕ → RationalSpectralPacket)
    (canonicalDepth donorDepth : ℕ → ℕ → ℕ) : Prop where
  toCanonical : ∀ k : ℕ, 1 ≤ k →
    ∃ C : ℚ, 0 < C ∧ ∀ i : ℕ, ∃ J n : ℕ,
      J + n + 1 ≤ canonicalDepth k i ∧
        canonicalDefect k J n ≤ C * (P k i).defect
  toDonor : ∀ k : ℕ, 1 ≤ k →
    ∃ C : ℚ, 0 < C ∧ ∀ J n : ℕ, ∃ i : ℕ,
      i ≤ donorDepth k (J + n + 1) ∧
        (P k i).defect ≤ C * canonicalDefect k J n

theorem BudgetedDefectTransport.toCalibrated
    {P : ℕ → ℕ → RationalSpectralPacket}
    {canonicalDepth donorDepth : ℕ → ℕ → ℕ}
    (T : BudgetedDefectTransport P canonicalDepth donorDepth) :
    CalibratedDefectTransport P := by
  constructor
  · intro k hk
    obtain ⟨C, hC, hmap⟩ := T.toCanonical k hk
    refine ⟨C, hC, ?_⟩
    intro i
    obtain ⟨J, n, _, hbound⟩ := hmap i
    exact ⟨J, n, hbound⟩
  · intro k hk
    obtain ⟨C, hC, hmap⟩ := T.toDonor k hk
    refine ⟨C, hC, ?_⟩
    intro J n
    obtain ⟨i, _, hbound⟩ := hmap J n
    exact ⟨i, hbound⟩

theorem canonicalDefectNull_of_donor
    (P : ℕ → ℕ → RationalSpectralPacket)
    (T : CalibratedDefectTransport P) (h : UniformDonorDefectNull P) :
    UniformCanonicalSpectralDefectNull := by
  intro k hk epsilon hepsilon
  obtain ⟨C, hC, hmap⟩ := T.toCanonical k hk
  obtain ⟨i, hi⟩ := h k hk (epsilon / C) (div_pos hepsilon hC)
  obtain ⟨J, n, hm⟩ := hmap i
  refine ⟨J, n, hm.trans_lt ?_⟩
  calc
    C * (P k i).defect < C * (epsilon / C) :=
      mul_lt_mul_of_pos_left hi hC
    _ = epsilon := by field_simp [hC.ne'] <;> ring

theorem donorDefectNull_of_canonical
    (P : ℕ → ℕ → RationalSpectralPacket)
    (T : CalibratedDefectTransport P)
    (h : UniformCanonicalSpectralDefectNull) :
    UniformDonorDefectNull P := by
  intro k hk epsilon hepsilon
  obtain ⟨C, hC, hmap⟩ := T.toDonor k hk
  obtain ⟨J, n, hj⟩ := h k hk (epsilon / C) (div_pos hepsilon hC)
  obtain ⟨i, hm⟩ := hmap J n
  refine ⟨i, hm.trans_lt ?_⟩
  calc
    C * canonicalDefect k J n < C * (epsilon / C) :=
      mul_lt_mul_of_pos_left hj hC
    _ = epsilon := by field_simp [hC.ne'] <;> ring

theorem CONJECTURE_ZETA_ODD_IFF_DONOR_DEFECT_NULL
    (P : ℕ → ℕ → RationalSpectralPacket)
    (T : CalibratedDefectTransport P) :
    CONJECTURE_ZETA_ODD ↔ UniformDonorDefectNull P := by
  constructor
  · intro h
    exact donorDefectNull_of_canonical P T
      (CONJECTURE_ZETA_ODD_IFF_UNIFORM_SPECTRAL_DEFECT_NULL.mp h)
  · intro h
    exact CONJECTURE_ZETA_ODD_IFF_UNIFORM_SPECTRAL_DEFECT_NULL.mpr
      (canonicalDefectNull_of_donor P T h)

theorem ALL_ODD_ZETA_IRRATIONAL_IFF_DONOR_DEFECT_NULL
    (hcomplete : IrrationalityToCanonicalAdmission)
    (P : ℕ → ℕ → RationalSpectralPacket)
    (T : CalibratedDefectTransport P) :
    AllOddZetaIrrational ↔ UniformDonorDefectNull P :=
  (ALL_ODD_ZETA_IRRATIONAL_IFF_CONJECTURE_ZETA_ODD hcomplete).trans
    (CONJECTURE_ZETA_ODD_IFF_DONOR_DEFECT_NULL P T)

theorem ALL_ODD_ZETA_IRRATIONAL_IFF_BUDGETED_DONOR_DEFECT_NULL
    (hcomplete : IrrationalityToCanonicalAdmission)
    (P : ℕ → ℕ → RationalSpectralPacket)
    (canonicalDepth donorDepth : ℕ → ℕ → ℕ)
    (T : BudgetedDefectTransport P canonicalDepth donorDepth) :
    AllOddZetaIrrational ↔ UniformDonorDefectNull P :=
  ALL_ODD_ZETA_IRRATIONAL_IFF_DONOR_DEFECT_NULL hcomplete P T.toCalibrated

end AttackOnZeta.ConjecturalClosureSpectral
