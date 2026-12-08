import MasterPackage.LanglandsPositiveTrace_uncompiled

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory
open scoped ENNReal BigOperators Topology ComplexConjugate

namespace MasterPackage.LanglandsHilbertSchmidtSaturation

open LanglandsAssembly LanglandsAssembly.NativeImports
open PoissonLelongTopLevel PLSIAxiomatic
open LanglandsDiagonalOperator LanglandsDiagonalResolvent
open LanglandsResolventArithmetic LanglandsAtomicTrace LanglandsPositiveTrace
open IndependentLanglandsClosure LanglandsIntegration

/-!
SOURCE PREPARED / UNCOMPILED.

The critical-copy diagonal resolvent is Hilbert--Schmidt already under
the registered critical-integrability provider, independently of RH.
Saturation of its energy by the full log derivative is the additional
spectral law. A single registered anchor per datum suffices, using
the exact positive off-axis decomposition. No assertion is made that
a prime-only operator or the analytic providers have been constructed.
-/

def columnEnergy (D : PoissonLelong.Datum)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D) : ℝ :=
  ∑' j : ZeroCopy D, ‖R (zeroBasisVector D j)‖ ^ 2

def HilbertSchmidtColumns (D : PoissonLelong.Datum)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D) : Prop :=
  Summable (fun j : ZeroCopy D => ‖R (zeroBasisVector D j)‖ ^ 2)

theorem scalar_anchor_norm_sq (B t : ℝ) :
    ‖((t : ℂ) - imaginaryAnchor B)⁻¹‖ ^ 2 = (B ^ 2 + t ^ 2)⁻¹ := by
  have hr : ((t : ℂ) - imaginaryAnchor B).re = t := by
    simp [imaginaryAnchor, Complex.sub_re, Complex.mul_re]
  have hi : ((t : ℂ) - imaginaryAnchor B).im = -B := by
    simp [Complex.sub_im, imaginaryAnchor_im]
  rw [Complex.sq_norm, Complex.normSq_inv, Complex.normSq_apply, hr, hi]
  congr 1 <;> ring

theorem scalar_anchor_energy (B t : ℝ) :
    B * ‖((t : ℂ) - imaginaryAnchor B)⁻¹‖ ^ 2 =
      criticalResolventWeight B t := by
  rw [scalar_anchor_norm_sq, criticalResolventWeight, div_eq_mul_inv]

theorem basis_column_norm (D : PoissonLelong.Datum) (z : ℂ)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) z R) (j : ZeroCopy D) :
    ‖R (zeroBasisVector D j)‖ = ‖((j.1 : ℂ) - z)⁻¹‖ := by
  classical
  rw [resolvent_basis_vector D z R hR j]
  exact lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2) j _

theorem anchor_column_energy (D : PoissonLelong.Datum) (B : ℝ)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R)
    (j : ZeroCopy D) :
    B * ‖R (zeroBasisVector D j)‖ ^ 2 = criticalResolventWeight B j.1 := by
  rw [basis_column_norm D _ R hR j, scalar_anchor_energy]

/-- At the actual operator level, Im R = B R* R. -/
theorem IMAGINARY_PART_EQ_RESOLVENT_GRAM
    (D : PoissonLelong.Datum) (B : ℝ)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R) :
    imaginaryPart R = (B : ℂ) • (R.adjoint.comp R) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  change imaginaryPart R x j = (B : ℂ) * R.adjoint (R x) j
  rw [IMAGINARY_PART_DIAGONAL D B R hR, adjoint_resolvent_readout D _ R hR,
    inverse_readout (ordinate D) _ R hR]
  let r : ℂ := ((j.1 : ℂ) - imaginaryAnchor B)⁻¹
  change (criticalResolventWeight B j.1 : ℂ) * x j =
    (B : ℂ) * (conj r * (r * x j))
  have hr : conj r * r = ((‖r‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have hw : (criticalResolventWeight B j.1 : ℂ) =
      (B : ℂ) * ((‖r‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (scalar_anchor_energy B j.1).symm
  rw [hw, ← hr]
  ring

theorem HAS_SUM_ANCHOR_WEIGHTED_COLUMNS
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R) :
    HasSum (fun j : ZeroCopy D => B * ‖R (zeroBasisVector D j)‖ ^ 2)
      (criticalResolvent D B) := by
  have he : (fun j : ZeroCopy D => B * ‖R (zeroBasisVector D j)‖ ^ 2) =
      fun j : ZeroCopy D => criticalResolventWeight B j.1 :=
    funext (anchor_column_energy D B R hR)
  rw [he]
  exact HAS_SUM_POISSON_WEIGHTS D A B H

theorem HAS_SUM_ANCHOR_COLUMNS
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R) :
    HasSum (fun j : ZeroCopy D => ‖R (zeroBasisVector D j)‖ ^ 2)
      (B⁻¹ * criticalResolvent D B) := by
  have hh := (HAS_SUM_ANCHOR_WEIGHTED_COLUMNS D A B H R hR).mul_left B⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ (ne_of_gt H.anchor_pos), one_mul] using hh

theorem ANCHOR_HILBERT_SCHMIDT
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R) :
    HilbertSchmidtColumns D R :=
  (HAS_SUM_ANCHOR_COLUMNS D A B H R hR).summable

theorem ANCHOR_ENERGY_EQ_CRITICAL
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R) :
    B * columnEnergy D R = criticalResolvent D B := by
  rw [columnEnergy, (HAS_SUM_ANCHOR_COLUMNS D A B H R hR).tsum_eq,
    ← mul_assoc, mul_inv_cancel₀ (ne_of_gt H.anchor_pos), one_mul]

/-- A single Hilbert--Schmidt resolvent controls every bounded resolvent
of the same graph by the resolvent identity. No spectral-growth input. -/
theorem RESOLVENT_COLUMN_COMPARISON
    (D : PoissonLelong.Datum) (z w : ℂ)
    (R S : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) z R)
    (hS : ResolventInverse (ordinate D) w S)
    (x : ZeroHilbert D) :
    ‖R x‖ ≤ (1 + ‖z - w‖ * ‖R‖) * ‖S x‖ := by
  have h := congrArg (fun L : ZeroHilbert D →L[ℂ] ZeroHilbert D => L x)
    (resolvent_identity (ordinate D) z w R S hR hS)
  change R x - S x = (z - w) • R (S x) at h
  have he : R x = S x + (z - w) • R (S x) := by
    rw [← h]
    abel
  calc
    ‖R x‖ = ‖S x + (z - w) • R (S x)‖ := congrArg norm he
    _ ≤ ‖S x‖ + ‖(z - w) • R (S x)‖ := norm_add_le _ _
    _ ≤ ‖S x‖ + ‖z - w‖ * (‖R‖ * ‖S x‖) := by
      rw [norm_smul]
      exact add_le_add_left
        (mul_le_mul_of_nonneg_left (R.le_opNorm (S x)) (norm_nonneg _)) _
    _ = _ := by ring

theorem HILBERT_SCHMIDT_OF_ONE_RESOLVENT
    (D : PoissonLelong.Datum) (z w : ℂ)
    (R S : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) z R)
    (hS : ResolventInverse (ordinate D) w S)
    (h : HilbertSchmidtColumns D S) :
    HilbertSchmidtColumns D R := by
  change Summable (fun j : ZeroCopy D => ‖S (zeroBasisVector D j)‖ ^ 2) at h
  let c : ℝ := 1 + ‖z - w‖ * ‖R‖
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hs : Summable (fun j : ZeroCopy D =>
      c ^ 2 * ‖S (zeroBasisVector D j)‖ ^ 2) := h.mul_left (c ^ 2)
  apply hs.of_nonneg_of_le
  · intro j
    exact sq_nonneg _
  · intro j
    have hh := RESOLVENT_COLUMN_COMPARISON D z w R S hR hS (zeroBasisVector D j)
    change ‖R (zeroBasisVector D j)‖ ≤ c * ‖S (zeroBasisVector D j)‖ at hh
    calc
      ‖R (zeroBasisVector D j)‖ ^ 2 ≤
          (c * ‖S (zeroBasisVector D j)‖) ^ 2 := by
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr hh
      _ = _ := by ring

theorem ALL_RESOLVENTS_HILBERT_SCHMIDT
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B)
    (z : ℂ) (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) z R) :
    HilbertSchmidtColumns D R := by
  have hi : (imaginaryAnchor B).im ≠ 0 := by
    rw [imaginaryAnchor_im]
    exact ne_of_gt H.anchor_pos
  obtain ⟨S, hS, _⟩ := nonreal_resolvent (ordinate D) (imaginaryAnchor B) hi
  exact HILBERT_SCHMIDT_OF_ONE_RESOLVENT D z _ R S hR hS
    (ANCHOR_HILBERT_SCHMIDT D A B H S hS)

/-- Difference of two resolvents is absolutely summable on the diagonal,
as follows from their Hilbert--Schmidt columns and the scalar identity.
The bound uses the elementary inequality 2ab <= a^2+b^2. -/
theorem RESOLVENT_DIFFERENCE_DIAGONAL_SUMMABLE
    (D : PoissonLelong.Datum) (z w : ℂ)
    (R S : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) z R)
    (hS : ResolventInverse (ordinate D) w S)
    (hHSR : HilbertSchmidtColumns D R) (hHSS : HilbertSchmidtColumns D S) :
    Summable (fun j : ZeroCopy D =>
      ‖(R - S) (zeroBasisVector D j) j‖) := by
  change Summable (fun j : ZeroCopy D => ‖R (zeroBasisVector D j)‖ ^ 2) at hHSR
  change Summable (fun j : ZeroCopy D => ‖S (zeroBasisVector D j)‖ ^ 2) at hHSS
  have hb : Summable (fun j : ZeroCopy D => ‖z-w‖ *
      (‖R (zeroBasisVector D j)‖^2 + ‖S (zeroBasisVector D j)‖^2) / 2) :=
    ((hHSR.add hHSS).mul_left ‖z-w‖).div_const 2
  apply hb.of_nonneg_of_le
  · intro j
    exact norm_nonneg _
  · intro j
    rw [resolvent_identity (ordinate D) z w R S hR hS]
    change ‖(z-w) * R (S (zeroBasisVector D j)) j‖ ≤ _
    rw [inverse_readout (ordinate D) z R hR, inverse_readout (ordinate D) w S hS]
    have he : zeroBasisVector D j j = 1 := by
      classical
      simp [zeroBasisVector, lp.single_apply_self]
    rw [he, mul_one, norm_mul, norm_mul,
      ← basis_column_norm D z R hR j, ← basis_column_norm D w S hS j]
    have hh : ‖R (zeroBasisVector D j)‖ * ‖S (zeroBasisVector D j)‖ ≤
        (‖R (zeroBasisVector D j)‖^2 + ‖S (zeroBasisVector D j)‖^2) / 2 := by
      nlinarith [sq_nonneg (‖R (zeroBasisVector D j)‖ - ‖S (zeroBasisVector D j)‖)]
    calc
      _ ≤ ‖z-w‖ * ((‖R (zeroBasisVector D j)‖^2 +
        ‖S (zeroBasisVector D j)‖^2) / 2) :=
        mul_le_mul_of_nonneg_left hh (norm_nonneg _)
      _ = _ := by ring

/-- Arithmetic already identifies the critical-copy Hilbert--Schmidt
energy. It is the equality with the full response that is open. -/
theorem ANCHOR_ENERGY_EQ_ARITHMETIC
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (i : C.langlandsFamily.Datum)
    (R : ZeroHilbert (M.globalAdapter.data i) →L[ℂ]
      ZeroHilbert (M.globalAdapter.data i))
    (hR : ResolventInverse (ordinate (M.globalAdapter.data i))
      (imaginaryAnchor (M.weightedReadout.anchor i)) R) :
    M.weightedReadout.anchor i * columnEnergy (M.globalAdapter.data i) R =
      M.weightedReadout.arithmeticLimit i :=
  (ANCHOR_ENERGY_EQ_CRITICAL (M.globalAdapter.data i) (M.globalAdapter.analytic i)
    (M.weightedReadout.anchor i) (M.weightedReadout.decomposition i) R hR).trans
    (AHVRPNT_WEIGHTED_READOUT_EXACT M.weightedReadout i).symm

/-- A genuine reverse edge: equality with the full logarithmic derivative,
not mere Hilbert--Schmidt membership, detects all off-line zeros. -/
theorem ANCHOR_SATURATION_IFF_CONSERVATION
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R) :
    B * columnEnergy D R = fullResolvent D B ↔
      PoissonLelong.SpectralConservation D := by
  rw [ANCHOR_ENERGY_EQ_CRITICAL D A B H R hR]
  constructor
  · intro h
    exact (AHVR_RESOLVENT_EXHAUSTION_IFF_PLSI_CONSERVATION D A B H).mp
      (le_of_eq h.symm)
  · intro h
    have hz := (AHVR_RESOLVENT_DEFECT_NULL_IFF_CRITICAL_LINE D A B H).mpr
      ((PoissonLelong.PLSI_SPECTRAL_CONSERVATION_IFF_CRITICAL_LINE D A).mp h)
    exact (sub_eq_zero.mp hz).symm

/-- Every off-line zero contributes a positive quantified gap to the
arithmetic saturation criterion. The measure atom includes multiplicity. -/
theorem OFF_AXIS_ATOM_LE_SATURATION_GAP
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R)
    (rho : ℂ) :
    (D.multiplicity rho : ℝ) * offAxisWeight B (rho.re, rho.im) ≤
      fullResolvent D B - B * columnEnergy D R := by
  rw [ANCHOR_ENERGY_EQ_CRITICAL D A B H R hR]
  change _ ≤ resolventExhaustionDefect D B
  rw [H.hadamard]
  let p : PoissonLelong.Plane := (rho.re, rho.im)
  have he : (∫ x in {p}, offAxisWeight B x ∂D.divisor) =
      (D.multiplicity rho : ℝ) * offAxisWeight B p := by
    rw [integral_singleton]
    have hm : D.divisor {p} = (D.multiplicity rho : ℝ≥0∞) := A.atom_multiplicity rho
    simp only [measureReal_def, hm, ENNReal.toReal_natCast, smul_eq_mul]
  rw [← he]
  exact integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall (offAxisWeight_nonneg B)) H.off_axis_integrable

theorem OFF_AXIS_ZERO_STRICT_SATURATION_GAP
    (D : PoissonLelong.Datum) (A : PoissonLelong.AnalyticProviders D)
    (B : ℝ) (H : ResolventDecomposition D B)
    (R : ZeroHilbert D →L[ℂ] ZeroHilbert D)
    (hR : ResolventInverse (ordinate D) (imaginaryAnchor B) R)
    (rho : ℂ) (hz : D.F rho = 0) (hoff : rho.re ≠ 0) :
    0 < fullResolvent D B - B * columnEnergy D R := by
  have hm : 0 < (D.multiplicity rho : ℝ) := by
    exact_mod_cast (A.multiplicity_exact rho).mp hz
  exact (mul_pos hm (offAxisWeight_pos B (rho.re, rho.im) hoff
    (H.zeros_left rho hz))).trans_le
      (OFF_AXIS_ATOM_LE_SATURATION_GAP D A B H R hR rho)

/-- The only conjectural scalar condition is saturation, not existence
of the zero-derived bounded inverse or its summability. -/
def FamilyHSSaturation
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C) : Prop :=
  ∀ i : C.langlandsFamily.Datum,
    let D := M.globalAdapter.data i
    let B := M.weightedReadout.anchor i
    ∃ R : ZeroHilbert D →L[ℂ] ZeroHilbert D,
      ResolventInverse (ordinate D) (imaginaryAnchor B) R ∧
      HilbertSchmidtColumns D R ∧ B * columnEnergy D R = fullResolvent D B

theorem FAMILY_HS_SATURATION_IFF_GLOBAL_PLSI
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C) :
    FamilyHSSaturation C M ↔ GlobalConservation M.globalAdapter := by
  constructor
  · intro h i
    obtain ⟨R, hR, _, hSat⟩ := h i
    exact (ANCHOR_SATURATION_IFF_CONSERVATION
      (M.globalAdapter.data i) (M.globalAdapter.analytic i)
      (M.weightedReadout.anchor i) (M.weightedReadout.decomposition i) R hR).mp hSat
  · intro h i
    let D := M.globalAdapter.data i
    let B := M.weightedReadout.anchor i
    have H : ResolventDecomposition D B := M.weightedReadout.decomposition i
    have hi : (imaginaryAnchor B).im ≠ 0 := by
      rw [imaginaryAnchor_im]
      exact ne_of_gt H.anchor_pos
    obtain ⟨R, hR, _⟩ := nonreal_resolvent (ordinate D) (imaginaryAnchor B) hi
    exact ⟨R, hR, ANCHOR_HILBERT_SCHMIDT D (M.globalAdapter.analytic i) B H R hR,
      (ANCHOR_SATURATION_IFF_CONSERVATION D (M.globalAdapter.analytic i)
        B H R hR).mpr (h i)⟩

theorem UNIVERSAL_PLSI_IFF_FAMILY_HS_SATURATION
    (C : ExactMasterContext) (M : ExactMasterBridgePackage C)
    (E : GrandSubfamilyEmbedding C.langlandsFamily M.universalFamily) :
    GlobalConservation M.universalAdapter ↔ FamilyHSSaturation C M :=
  (UNIVERSAL_PLSI_IFF_GRAND_RH C M E).trans
    ((PLSI_SPECTRAL_CONSERVATION_IFF_GRAND_RH
      C.langlandsFamily M.globalAdapter).symm.trans
      (FAMILY_HS_SATURATION_IFF_GLOBAL_PLSI C M).symm)

theorem ROOT_IFF_HS_SATURATION_AND_ARITHMETIC (P : Providers) :
    Root P ↔ FamilyHSSaturation P.context P.langlands ∧ arithmeticCoordinates P := by
  have h := UNIVERSAL_PLSI_IFF_FAMILY_HS_SATURATION
    P.context P.langlands P.grandEmbedding
  exact ⟨fun hr => ⟨h.mp hr.1, hr.2⟩, fun hr => ⟨h.mpr hr.1, hr.2⟩⟩

theorem HS_SATURATION_AND_ARITHMETIC_TO_CONSEQUENCES
    (P : Providers) (X : Coverage P)
    (h : FamilyHSSaturation P.context P.langlands)
    (ha : arithmeticCoordinates P) :
    Consequences P X :=
  ROOT_TO_CONSEQUENCES P X ((ROOT_IFF_HS_SATURATION_AND_ARITHMETIC P).mpr ⟨h, ha⟩)

end MasterPackage.LanglandsHilbertSchmidtSaturation

#print axioms MasterPackage.LanglandsHilbertSchmidtSaturation.ANCHOR_ENERGY_EQ_ARITHMETIC
#print axioms MasterPackage.LanglandsHilbertSchmidtSaturation.IMAGINARY_PART_EQ_RESOLVENT_GRAM
#print axioms MasterPackage.LanglandsHilbertSchmidtSaturation.ALL_RESOLVENTS_HILBERT_SCHMIDT
#print axioms MasterPackage.LanglandsHilbertSchmidtSaturation.RESOLVENT_DIFFERENCE_DIAGONAL_SUMMABLE
#print axioms MasterPackage.LanglandsHilbertSchmidtSaturation.OFF_AXIS_ATOM_LE_SATURATION_GAP
#print axioms MasterPackage.LanglandsHilbertSchmidtSaturation.ROOT_IFF_HS_SATURATION_AND_ARITHMETIC
