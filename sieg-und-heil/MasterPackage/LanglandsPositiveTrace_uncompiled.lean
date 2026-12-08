import MasterPackage.LanglandsAtomicTrace_uncompiled
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Bilinear

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology ComplexConjugate

namespace MasterPackage.LanglandsPositiveTrace

open LanglandsAssembly LanglandsAssembly.NativeImports
open PoissonLelongTopLevel PLSIAxiomatic
open LanglandsDiagonalOperator LanglandsDiagonalResolvent
open LanglandsResolventArithmetic LanglandsAtomicTrace

/-!
SOURCE PREPARED / UNCOMPILED.

For the actual diagonal resolvent R=(T-iB)^{-1}, construct its imaginary
part using the Hilbert-space adjoint. Its positive diagonal admits an
absolutely operator-norm summable expansion into rank-one projections
with nonnegative summable coefficients. This is a concrete nuclear
representation of the positive imaginary part. It does not assert that
the entire complex resolvent is trace class, and does not rely on an
abstract trace-class predicate supplied as an input.
-/

theorem weight_nonneg (B t : ℝ) (hB : 0 ≤ B) :
    0 ≤ criticalResolventWeight B t := by
  unfold criticalResolventWeight
  exact div_nonneg hB (by positivity)

section Projections

variable {ι : Type}

def coordinateProjection (i : ι) : Hilbert ι →L[ℂ] Hilbert ι := by
  classical
  exact boundedMultiplier (fun j => if j = i then 1 else 0)
    1 zero_le_one (by intro j; split_ifs <;> simp)

theorem projection_same (i : ι) (x : Hilbert ι) :
    coordinateProjection i x i = x i := by
  classical
  change (if i = i then (1 : ℂ) else 0) * x i = _
  simp

theorem projection_other (i j : ι) (h : j ≠ i) (x : Hilbert ι) :
    coordinateProjection i x j = 0 := by
  classical
  change (if j = i then (1 : ℂ) else 0) * x j = _
  simp [h]

theorem projection_norm_le (i : ι) : ‖coordinateProjection i‖ ≤ 1 := by
  unfold coordinateProjection
  exact boundedMultiplier_norm _ _ _ _

theorem projection_eq_single (i : ι) (x : Hilbert ι) :
    coordinateProjection i x = by
      classical
      exact lp.single 2 i (x i) := by
  classical
  apply lp.ext
  funext j
  by_cases h : j = i
  · subst j
    rw [projection_same, lp.single_apply_self]
  · rw [projection_other i j h, lp.single_apply_ne 2 i _ h]

end Projections

def imaginaryPart {ι : Type} (R : Hilbert ι →L[ℂ] Hilbert ι) :
    Hilbert ι →L[ℂ] Hilbert ι :=
  ((2 * Complex.I : ℂ)⁻¹) • (R - R.adjoint)

theorem resolvent_basis_vector
    (D : PoissonLelong.Datum) (z : ℂ)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) z R) (i : ZeroCopy D) :
    R (zeroBasisVector D i) = by
      classical
      exact lp.single 2 i (((i.1 : ℂ) - z)⁻¹) := by
  classical
  apply lp.ext
  funext j
  change R (zeroBasisVector D i) j = _
  rw [inverse_readout (ordinate D) z R hR]
  unfold zeroBasisVector
  by_cases h : j = i
  · subst j
    simp [lp.single_apply_self, ordinate]
  · simp [lp.single_apply_ne 2 i _ h]

theorem adjoint_resolvent_readout
    (D : PoissonLelong.Datum) (z : ℂ)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) z R)
    (x : ZeroHilbert D) (i : ZeroCopy D) :
    R.adjoint x i = conj (((i.1 : ℂ) - z)⁻¹) * x i := by
  classical
  have hh := R.adjoint_inner_right (zeroBasisVector D i) x
  rw [resolvent_basis_vector D z R hR i] at hh
  unfold zeroBasisVector at hh
  rw [lp.inner_single_left, lp.inner_single_left] at hh
  simpa [RCLike.inner_apply, mul_comm] using hh

theorem IMAGINARY_PART_DIAGONAL
    (D : PoissonLelong.Datum) (B : ℝ)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R)
    (x : ZeroHilbert D) (i : ZeroCopy D) :
    imaginaryPart R x i = (criticalResolventWeight B i.1 : ℂ) * x i := by
  change ((2 * Complex.I : ℂ)⁻¹) * (R x i - R.adjoint x i) = _
  rw [inverse_readout (ordinate D) (imaginaryAnchor B) R hR,
    adjoint_resolvent_readout D (imaginaryAnchor B) R hR]
  change ((2 * Complex.I : ℂ)⁻¹) *
    ((((i.1 : ℂ) - imaginaryAnchor B)⁻¹) * x i -
      conj (((i.1 : ℂ) - imaginaryAnchor B)⁻¹) * x i) = _
  rw [← sub_mul, RCLike.sub_conj]
  have hi : (((i.1 : ℂ) - imaginaryAnchor B)⁻¹).im =
      criticalResolventWeight B i.1 := POISSON_RESOLVENT_KERNEL_EQ B i.1
  change ((2 * Complex.I : ℂ)⁻¹) *
      (2 * ((((i.1 : ℂ) - imaginaryAnchor B)⁻¹).im : ℂ) *
        Complex.I * x i) = _
  rw [hi]
  field_simp [Complex.I_ne_zero] <;> ring

/-- Positivity of the actual operator, not just of its coordinate readout. -/
theorem IMAGINARY_PART_POSITIVE
    (D : PoissonLelong.Datum) (B : ℝ) (hB : 0 ≤ B)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R)
    (x : ZeroHilbert D) :
    0 ≤ (inner ℂ x (imaginaryPart R x)).re := by
  have hh := (lp.hasSum_inner x (imaginaryPart R x)).map
    Complex.reCLM Complex.reCLM.continuous
  change HasSum (fun i : ZeroCopy D =>
    (inner ℂ (x i) (imaginaryPart R x i)).re)
    (inner ℂ x (imaginaryPart R x)).re at hh
  rw [← hh.tsum_eq]
  apply tsum_nonneg
  intro i
  rw [IMAGINARY_PART_DIAGONAL D B R hR x i]
  change 0 ≤ (inner ℂ (x i) ((criticalResolventWeight B i.1 : ℂ) • x i)).re
  rw [inner_smul_right, Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (weight_nonneg B i.1 hB) inner_self_nonneg

def traceTerm (D : PoissonLelong.Datum) (B : ℝ) (i : ZeroCopy D) :
    ZeroHilbert D →L[ℂ] ZeroHilbert D :=
  (criticalResolventWeight B i.1 : ℂ) • coordinateProjection i

theorem traceTerm_same (D : PoissonLelong.Datum) (B : ℝ)
    (i : ZeroCopy D) (x : ZeroHilbert D) :
    traceTerm D B i x i = (criticalResolventWeight B i.1 : ℂ) * x i := by
  change (criticalResolventWeight B i.1 : ℂ) * coordinateProjection i x i = _
  rw [projection_same]

theorem traceTerm_other (D : PoissonLelong.Datum) (B : ℝ)
    (i j : ZeroCopy D) (h : j ≠ i) (x : ZeroHilbert D) :
    traceTerm D B i x j = 0 := by
  change (criticalResolventWeight B i.1 : ℂ) * coordinateProjection i x j = 0
  rw [projection_other i j h, mul_zero]

/-- Every term has range in the line generated by the actual basis vector. -/
theorem traceTerm_rank_one_range (D : PoissonLelong.Datum) (B : ℝ)
    (i : ZeroCopy D) (x : ZeroHilbert D) :
    traceTerm D B i x =
      ((criticalResolventWeight B i.1 : ℂ) * x i) • zeroBasisVector D i := by
  classical
  apply lp.ext
  funext j
  by_cases hj : j = i
  · subst j
    change traceTerm D B i x i =
      ((criticalResolventWeight B i.1 : ℂ) * x i) * zeroBasisVector D i i
    rw [traceTerm_same]
    simp [zeroBasisVector, lp.single_apply_self]
  · change traceTerm D B i x j =
      ((criticalResolventWeight B i.1 : ℂ) * x i) * zeroBasisVector D i j
    rw [traceTerm_other D B i j hj]
    simp [zeroBasisVector, lp.single_apply_ne 2 i _ hj]

theorem traceTerm_norm_le (D : PoissonLelong.Datum) (B : ℝ) (hB : 0 ≤ B)
    (i : ZeroCopy D) :
    ‖traceTerm D B i‖ ≤ criticalResolventWeight B i.1 := by
  unfold traceTerm
  rw [norm_smul, Complex.norm_of_nonneg (weight_nonneg B i.1 hB)]
  exact (mul_le_mul_of_nonneg_left (projection_norm_le i)
    (weight_nonneg B i.1 hB)).trans_eq (mul_one _)

theorem traceTerm_norm_summable
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B) :
    Summable (fun i : ZeroCopy D => ‖traceTerm D B i‖) := by
  apply (HAS_SUM_POISSON_WEIGHTS D A B H).summable.of_nonneg_of_le
  · intro i
    exact norm_nonneg _
  · exact traceTerm_norm_le D B H.anchor_pos.le

/-- The absolutely convergent rank-one series sums to the actual imaginary
part of the resolvent. Evaluation at each coordinate is continuous. -/
theorem HAS_SUM_RANK_ONE_IMAGINARY_PART
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R) :
    HasSum (traceTerm D B) (imaginaryPart R) := by
  classical
  have hs : Summable (traceTerm D B) :=
    (HAS_SUM_POISSON_WEIGHTS D A B H).summable.of_norm_bounded
      (traceTerm_norm_le D B H.anchor_pos.le)
  have he : (∑' i, traceTerm D B i) = imaginaryPart R := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext j
    let E : (ZeroHilbert D →L[ℂ] ZeroHilbert D) →L[ℂ] ℂ :=
      (lp.evalCLM ℂ (fun _ : ZeroCopy D => ℂ) 2 j).comp
        (ContinuousLinearMap.apply ℂ (ZeroHilbert D) x)
    have hh := hs.hasSum.map E E.continuous
    change HasSum (fun i : ZeroCopy D => traceTerm D B i x j)
      ((∑' i, traceTerm D B i) x j) at hh
    change (∑' i, traceTerm D B i) x j = imaginaryPart R x j
    rw [← hh.tsum_eq, tsum_eq_single j]
    · rw [traceTerm_same, IMAGINARY_PART_DIAGONAL D B R hR]
    · intro i hi
      exact traceTerm_other D B i j (Ne.symm hi) x
  rw [← he]
  exact hs.hasSum

/-- Concrete positive nuclear certificate: exact diagonal, summable weights,
rank-one ranges and an absolutely convergent operator expansion. The
scalar trace is the sum of those rank-one coefficients. -/
def PositiveTraceCertificate
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (i : C.langlandsFamily.Datum) : Prop :=
  let D := M.globalAdapter.data i
  let B := M.weightedReadout.anchor i
  ∃ R : ZeroHilbert D →L[ℂ] ZeroHilbert D,
    ResolventInverse (ordinate D) (imaginaryAnchor B) R ∧
    (∀ x, 0 ≤ (inner ℂ x (imaginaryPart R x)).re) ∧
    (∀ j x, traceTerm D B j x =
      ((criticalResolventWeight B j.1 : ℂ) * x j) • zeroBasisVector D j) ∧
    Summable (fun j : ZeroCopy D => ‖traceTerm D B j‖) ∧
    HasSum (traceTerm D B) (imaginaryPart R) ∧
    HasSum (fun j : ZeroCopy D => criticalResolventWeight B j.1)
      (M.weightedReadout.arithmeticLimit i) ∧
    M.weightedReadout.arithmeticLimit i = fullResolvent D B

theorem POSITIVE_TRACE_CERTIFICATE_OF_CONSERVATION
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (h : GlobalConservation M.globalAdapter) (i : C.langlandsFamily.Datum) :
    PositiveTraceCertificate C M i := by
  let D := M.globalAdapter.data i
  let B := M.weightedReadout.anchor i
  have H : ResolventDecomposition D B := M.weightedReadout.decomposition i
  have hIm : (imaginaryAnchor B).im ≠ 0 := by
    rw [imaginaryAnchor_im]
    exact ne_of_gt H.anchor_pos
  obtain ⟨R, hR, _⟩ := nonreal_resolvent (ordinate D) (imaginaryAnchor B) hIm
  refine ⟨R, hR, IMAGINARY_PART_POSITIVE D B H.anchor_pos.le R hR,
    traceTerm_rank_one_range D B,
    traceTerm_norm_summable D (M.globalAdapter.analytic i) B H,
    HAS_SUM_RANK_ONE_IMAGINARY_PART D (M.globalAdapter.analytic i) B H R hR,
    HAS_SUM_POISSON_WEIGHTS_TO_ARITHMETIC C M i, ?_⟩
  have h₁ := POISSON_READOUT_EQ_CRITICAL D (M.globalAdapter.analytic i) (h i) B
  have h₂ := POISSON_READOUT_EQ_FULL_RESOLVENT D (M.globalAdapter.analytic i) (h i) B H
  exact (AHVRPNT_WEIGHTED_READOUT_EXACT M.weightedReadout i).trans
    (h₁.symm.trans h₂)

theorem ROOT_TO_POSITIVE_TRACE_FAMILY
    (P : IndependentLanglandsClosure.Providers)
    (h : IndependentLanglandsClosure.Root P) :
    ∀ i, PositiveTraceCertificate P.context P.langlands i := by
  have hg := (PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
    P.context.langlandsFamily P.langlands.globalAdapter).mpr
    ((LanglandsIntegration.UNIVERSAL_PLSI_IFF_GRAND_RH
      P.context P.langlands P.grandEmbedding).mp h.1)
  exact POSITIVE_TRACE_CERTIFICATE_OF_CONSERVATION P.context P.langlands hg

theorem ROOT_IFF_CONSEQUENCES_AND_POSITIVE_TRACE
    (P : IndependentLanglandsClosure.Providers)
    (X : IndependentLanglandsClosure.Coverage P) :
    IndependentLanglandsClosure.Root P ↔
      IndependentLanglandsClosure.Consequences P X ∧
      ResolventFamilyCertificate P ∧
      (∀ i, PositiveTraceCertificate P.context P.langlands i) :=
  ⟨fun h => ⟨IndependentLanglandsClosure.ROOT_TO_CONSEQUENCES P X h,
      ROOT_TO_RESOLVENT_FAMILY P h, ROOT_TO_POSITIVE_TRACE_FAMILY P h⟩,
    fun h => (IndependentLanglandsClosure.ROOT_IFF_CONSEQUENCES P X).mpr h.1⟩

end MasterPackage.LanglandsPositiveTrace

#print axioms MasterPackage.LanglandsPositiveTrace.IMAGINARY_PART_DIAGONAL
#print axioms MasterPackage.LanglandsPositiveTrace.IMAGINARY_PART_POSITIVE
#print axioms MasterPackage.LanglandsPositiveTrace.HAS_SUM_RANK_ONE_IMAGINARY_PART
#print axioms MasterPackage.LanglandsPositiveTrace.ROOT_IFF_CONSEQUENCES_AND_POSITIVE_TRACE
