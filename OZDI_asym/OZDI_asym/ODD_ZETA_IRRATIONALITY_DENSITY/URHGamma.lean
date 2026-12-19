import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHConditional
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

/-!
# A comparison using only finite completion parameters and prime statistics

The reference function is fixed by a polynomial, an exponential scale
and finitely many real gamma factors with complex shifts. The final
inequality does not depend on the centered divisor or completion.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open scoped Topology

structure GammaData where
  polynomial : Polynomial ℂ
  scale : ℝ
  degree : ℕ
  shift : Fin degree → ℂ

def GammaData.factor (A : GammaData) (z : ℂ) : ℂ :=
  A.polynomial.eval z * Complex.exp ((A.scale : ℂ) * z) *
    ∏ k, Complex.Gammaℝ (z + 1/2 + A.shift k)

/-- Analytic identification on a right half-plane. No statement about
zeros or derivatives of the completion factor is included. -/
structure GammaExpansion (D : PoissonLelong.Datum) (A : GammaData) where
  coeff : ℕ → ℂ
  one : coeff 1 = 1
  converges : ∃ s : ℂ, LSeriesSummable coeff s
  right : ∃ r : ℝ, ∀ z : ℂ, r < z.re →
    D.F z = A.factor z * LSeries coeff (z + 1/2)

def GammaExpansion.toFactorization {D : PoissonLelong.Datum} {A : GammaData}
    (H : GammaExpansion D A) (ha : Differentiable ℂ D.F)
    (dec : ∀ j, ResolventDecomposition D (oddAnchor j)) :
    Factorization D where
  factor := A.factor
  coeff := H.coeff
  one := H.one
  converges := H.converges
  large := by
    obtain ⟨r,hr⟩ := H.right
    obtain ⟨s,hs⟩ := H.converges
    filter_upwards [oddAnchor_grows.eventually (eventually_gt_atTop r),
      oddAnchor_grows.eventually (eventually_gt_atTop s.re)] with j hj hjs
    let z := (oddAnchor j : ℂ)
    let L (w : ℂ) := LSeries H.coeff (w + 1/2)
    have hzr : r < z.re := by simpa [z] using hj
    have he : D.F =ᶠ[𝓝 z] fun w => A.factor w * L w := by
      filter_upwards [(Complex.continuous_re.tendsto z).eventually (Ioi_mem_nhds hzr)]
        with w hw
      exact hr w hw
    have hc : LSeries.abscissaOfAbsConv H.coeff < (z + 1/2).re := by
      refine hs.abscissaOfAbsConv_le.trans_lt (EReal.coe_lt_coe_iff.mpr ?_)
      simp [z]
      linarith
    have hd : DifferentiableAt ℂ L z :=
      differentiableAt_comp_add_const.mpr (LSeries_hasDerivAt hc).differentiableAt
    have hn : L z ≠ 0 := by
      intro h
      have hz : A.factor z * L z = 0 := by rw [h, mul_zero]
      exact (dec j).anchor_nonzero (he.self_of_nhds.trans hz)
    refine ⟨((ha z).div hd hn).congr_of_eventuallyEq ?_, he⟩
    filter_upwards [he,hd.continuousAt.eventually_ne hn] with w hw hw'
    change A.factor w = D.F w / L w
    rw [hw, mul_div_cancel_right₀ _ hw']

/-- The extra motivic cover reduces the two arithmetic estimates to a
single test on the existing Grand prime statistic. -/
theorem canonical_iff_gamma (F : RHFamilyData) (C : DownwardProviders F)
    (cover : ZeroCover F.motivic.marked (grandMarked F.grand))
    {G : GlobalPLSIAdapter F.grand.nontrivialZero}
    {H : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G H P)
    (ident : E.primeStatistic = F.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : F.grand.Datum → GammaData)
    (expansion : ∀ i, GammaExpansion (G.data i) (A i)) :
    UNIVERSAL_RH (canonicalFamily F) ↔
      ∀ i, FactorBound (A i).factor (F.grand.primeStatistic i) := by
  let T := fun i => (expansion i).toFactorization (G.analytic i).entire (dec i)
  constructor
  · intro hu i
    have hg := ((canonical_iff_grand_motivic F C).mp hu).1
    rw [← ident]
    exact ((fromAHVRPNT E dec).iff_factor i (T i)).mp (hg i)
  · intro hb
    exact canonical_urh_of_ahvrpnt F C cover E ident dec T hb

theorem selected_urh_iff_gamma (C : DownwardProviders selectedFamilies)
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
    {H : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G H P)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : selectedFamilies.grand.Datum → GammaData)
    (expansion : ∀ i, GammaExpansion (G.data i) (A i)) :
    UNIVERSAL_RH selectedUniversal ↔
      ∀ i, FactorBound (A i).factor (selectedFamilies.grand.primeStatistic i) :=
  canonical_iff_gamma selectedFamilies C cover E ident dec A expansion

#print axioms New.grh
#print axioms literal_dirichlet_line
#print axioms literal_degree_one
#print axioms canonical_iff_grand_motivic
#print axioms CenteredDivisor.readout
#print axioms movingReadout
#print axioms testIntegral_le
#print axioms testIntegral_tendsto
#print axioms fromAHVRPNT
#print axioms OddReconstruction.iff_prime
#print axioms canonical_iff_prime
#print axioms odd_log_derivative_tendsto
#print axioms Factorization.approx
#print axioms FactorBound.prime
#print axioms OddReconstruction.iff_factor
#print axioms canonical_iff_factors
#print axioms canonical_urh_of_ahvrpnt
#print axioms GammaExpansion.toFactorization
#print axioms canonical_iff_gamma
#print axioms selected_iff_grand_motivic
#print axioms selected_iff_prime
#print axioms selected_urh_of_odd_primes
#print axioms selected_urh_iff_factors
#print axioms selected_urh_of_factors
#print axioms selected_urh_of_ahvrpnt
#print axioms selected_urh_iff_gamma

end Secondgen.Admission.OddURH

end
