import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBXSplit
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBXCutoff
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBXForward
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHXi
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHPair

/-!
# The five BX derivations of DAI/URH_CONDITIONAL_CLOSURE_B-TIER.txt

The active route uses two sectors and the seven stated supplier contracts.
The optional single-anchor construction stays on the same family. The
reflected-pair comparison uses the stronger centered divisor structure.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter MeasureTheory LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic

section Active

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}

/-- BX-01. H-01 through H-05 suffice for the exact equivalence with H-06 and H-07. -/
theorem selected_iff_sparse_budgets (C : DownwardProviders selectedFamilies)
    (G : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (M : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m)) :
    UNIVERSAL_RH selectedUniversal ↔
      (∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1) ∧
      (∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) := by
  have W : ∀ k, AxisReadout (selectedExtra k) (Sum.elim bG bM k)
      (Sum.elim fG fM k) (Sum.elim aG aM k) := by
    rintro (g|m)
    · exact G g
    · exact M m
  have h := universal_iff_sparse_exhaustion selectedUniversal.nontrivialZero
    selectedExtra (selected_split C) W
  simp only [frequently_atTop] at h
  refine h.trans ?_
  constructor
  · intro j
    exact ⟨fun g => j (.inl g), fun m => j (.inr m)⟩
  · rintro ⟨hg,hm⟩ (g|m)
    · exact hg g
    · exact hm m

/-- E.ROOT with the seven inputs in register order. -/
theorem selected_b_tier_root
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  (selected_iff_sparse_budgets ⟨h1,h2,h3⟩ h4 h5).mpr ⟨h6,h7⟩

end Active

/-- Under the two-sided centered divisor hypotheses, even a liminf
bound recovers the exact sparse conditions for the two sectors.
No motivic-to-Grand cover or AHVRPNT family extension is required. -/
theorem selected_iff_liminf (C : DownwardProviders selectedFamilies)
    {b f a : selectedFamilies.grand.Datum ⊕ selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (D : ∀ k, CenteredDivisor (selectedExtra k))
    (hg : ∀ k, Tendsto (b k) atTop atTop)
    (hi : ∀ k j, MeasureTheory.Integrable (axisKernel (b k j)) (D k).divisor)
    (gap : ∀ k j, f k j - a k j = ∫ p, axisKernel (b k j) p ∂(D k).divisor) :
    UNIVERSAL_RH selectedUniversal ↔ ∀ k, gapLiminf (b k) (f k) (a k) ≤ 1 := by
  have W : ∀ k, AxisReadout (selectedExtra k) (b k) (f k) (a k) :=
    fun k => (D k).readout (hg k) (hi k) (gap k)
  exact (universal_iff_sparse_exhaustion selectedUniversal.nontrivialZero
    selectedExtra (selected_split C) W).trans
      (forall_congr' fun k => (D k).sparse_iff_liminf_le_one (hg k) (hi k) (gap k))

/-- BX-03. Both identifications refer to this object at this anchor. -/
def arithmeticReadout {ι : Type} {Z : ι → ℂ → Prop} (G : GlobalPLSIAdapter Z)
    (i : ι) {B R A : ℕ → ℝ} (hg : Tendsto B atTop atTop)
    (dec : ∀ j, ResolventDecomposition (G.data i) (B j))
    (hr : ∀ j, R j = fullResolvent (G.data i) (B j))
    (ha : ∀ j, A j = criticalResolvent (G.data i) (B j)) :
    AxisReadout (Z i) B R A := by
  rw [funext hr, funext ha]
  exact movingReadout G i hg dec

/-- BX-05. The two sides use exactly the marked family U. -/
theorem exhaustion_iff_urh (U : UniversalCompletedLFamily)
    {G : GlobalPLSIAdapter U.nontrivialZero} {H : PrincipalAHVR} {P : PrincipalAHVRPNT}
    {E : AHVRPNTFamilyExtension G H P} (W : WeightedArithmeticReadout E) :
    AHVRPNTUniversalResolventExhaustion W ↔ UNIVERSAL_RH U :=
  (AHVRPNT_EXHAUSTION_IFF_GLOBAL_PLSI W).trans
    (PLSI_SPECTRAL_CONSERVATION_IFF_UNIVERSAL_RH U G)

/-- Retain both sectors, with a different threshold below two for each object. -/
theorem selected_iff_pair_factors (C : DownwardProviders selectedFamilies)
    (G : OddReconstruction selectedFamilies.grand.nontrivialZero)
    (M : OddReconstruction selectedFamilies.motivic.marked.nontrivialZero)
    (A : ∀ i, Factorization (G.adapter.data i))
    (B : ∀ i, Factorization (M.adapter.data i)) :
    UNIVERSAL_RH selectedUniversal ↔
      (∀ i, PairFactorBound (A i).factor (G.prime i)) ∧
      (∀ i, PairFactorBound (B i).factor (M.prime i)) :=
  (selected_iff_grand_motivic C).trans
    (and_congr (forall_congr' fun i => G.iff_pair_factor i (A i))
      (forall_congr' fun i => M.iff_pair_factor i (B i)))

/-- The gamma alternative retains all of its structural inputs. -/
theorem selected_urh_iff_gamma_pair (C : DownwardProviders selectedFamilies)
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
    {H : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G H P)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : selectedFamilies.grand.Datum → GammaData)
    (expansion : ∀ i, GammaExpansion (G.data i) (A i)) :
    UNIVERSAL_RH selectedUniversal ↔
      ∀ i, PairFactorBound (A i).factor (selectedFamilies.grand.primeStatistic i) := by
  refine (selected_urh_iff_gamma C cover E ident dec A expansion).trans ?_
  rw [← ident]
  refine forall_congr' fun i => ?_
  let T := (expansion i).toFactorization (G.analytic i).entire (dec i)
  let W := fromAHVRPNT E dec
  exact (W.iff_factor i T).symm.trans (W.iff_pair_factor i T)

theorem selected_urh_iff_xi_pair (C : DownwardProviders selectedFamilies)
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
    {H : PrincipalAHVR}
    (E : AHVRPNTFamilyExtension G H principalMomentPNT)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : ∀ i, i ≠ E.principalIndex → Factorization (G.data i))
    (xi : XiGerm (G.data E.principalIndex) 0) :
    UNIVERSAL_RH selectedUniversal ↔
      ∀ i, ∀ h : i ≠ E.principalIndex,
        PairFactorBound (A i h).factor (selectedFamilies.grand.primeStatistic i) := by
  refine (selected_urh_iff_xi C cover E ident dec A xi).trans ?_
  rw [← ident]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  let W := fromAHVRPNT E dec
  exact (W.iff_factor i (A i hi)).symm.trans (W.iff_pair_factor i (A i hi))

#print axioms finiteHecke_zero_cover
#print axioms DownwardProviders.dedekind_cover
#print axioms DownwardProviders.finiteHecke_cover
#print axioms literal_character_zero_iff
#print axioms selectedExtra
#print axioms selected_split
#print axioms selected_iff_sparse_budgets
#print axioms selected_b_tier_root
#print axioms AxisReadout.eventual_cutoffs_of_line
#print axioms AxisReadout.iff_cutoffs_threshold
#print axioms AxisReadout.iff_nested_cutoffs
#print axioms universal_iff_cutoffs_threshold
#print axioms universal_iff_nested_cutoffs
#print axioms arithmeticReadout
#print axioms AxisReadout.toForward
#print axioms ForwardReadout.eventual_excess
#print axioms bx04_forward
#print axioms exhaustion_iff_urh
#print axioms scaled_axisKernel_tendsto
#print axioms CenteredDivisor.pair_excess
#print axioms CenteredDivisor.iff_below_two
#print axioms OddReconstruction.iff_pair_factor
#print axioms CenteredDivisor.iff_liminf_lt_two
#print axioms CenteredDivisor.sparse_iff_liminf_le_one
#print axioms CenteredDivisor.sparse_of_one_add_error
#print axioms selected_iff_liminf
#print axioms selected_iff_pair_factors
#print axioms selected_urh_iff_gamma_pair
#print axioms selected_urh_iff_xi_pair
#print axioms principal_critical_eq
#print axioms principal_read_iff_line
#print axioms XiGerm.read
#print axioms selected_urh_iff_anchor
#print axioms selected_urh_iff_xi
#print axioms selected_spine_iff_xi
#print axioms ahvrKernel_eq_oddWeight
#print axioms ahvrZeroTest_eq_oddTest
#print axioms principalMomentPNT
#print axioms principal_limit
#print axioms principal_ordinates
#print axioms principal_window_limit
#print axioms principal_response_limit
#print axioms principal_estimate
#print axioms principal_prime_bound
#print axioms literal_all_iff_exists
#print axioms canonical_spine
#print axioms canonical_spine_iff
#print axioms canonical_iff_gamma
#print axioms selected_urh_iff_gamma
#print axioms selected_spine_iff_primes
#print axioms selected_spine_of_factors
#print axioms selected_spine_iff_gamma
#print axioms selected_spine_iff_other_factors

end Secondgen.Admission.OddURH

end
