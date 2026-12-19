import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHBlock
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHMean

/-!
# Conditional URH from logarithmic prime comparisons

The two-sector route keeps the original coverage providers. For a single
Grand test the motivic-to-Grand cover is an additional argument. The
forward implication allows an upper error in place of exact reconstruction.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel LanglandsAssembly.PLSIAxiomatic
open scoped Topology

/-- Only overestimation by the statistic can hide an off-axis pair.
The tail in X may depend on both n and N. -/
def BlockCeiling (D : PoissonLelong.Datum) (P : ℕ → ℕ → ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ᶠ n in atTop, ∀ N : ℕ, ∀ᶠ X in atTop,
    P n N X ≤ logMoment (fun j => criticalResolvent D (oddAnchor j)) n + δ

theorem BlockLimit.ceiling {D : PoissonLelong.Datum} {P : ℕ → ℕ → ℕ → ℝ}
    (h : BlockLimit D P) (dec : ∀ j, ResolventDecomposition D (oddAnchor j))
    {δ : ℝ} (hd : 0 < δ) : BlockCeiling D P δ := by
  refine Eventually.of_forall fun n N => ?_
  have hl : logMoment (fun j => testIntegral D j N) n ≤
      logMoment (fun j => criticalResolvent D (oddAnchor j)) n :=
    logAverage_mono (f := fun j => oddAnchor j * testIntegral D j N)
      (g := fun j => oddAnchor j * criticalResolvent D (oddAnchor j))
      (fun j => mul_le_mul_of_nonneg_left (testIntegral_le (dec j) N) (oddAnchor_pos j).le) n
  exact ((h n N).eventually (Iio_mem_nhds (hl.trans_lt (lt_add_of_pos_right _ hd)))).mono
    fun _ hX => le_of_lt hX

theorem line_of_block_ceiling {ι : Type} {Z : ι → ℂ → Prop}
    (G : GlobalPLSIAdapter Z) (i : ι) (L : Factorization (G.data i))
    (dec : ∀ j, ResolventDecomposition (G.data i) (oddAnchor j))
    {P : ℕ → ℕ → ℕ → ℝ} {c δ : ℝ} (hcd : c + δ < 2)
    (upper : BlockCeiling (G.data i) P δ) (good : BlockBound (factorTerm L.factor) P c) :
    ∀ s, Z i s → s.re = (1:ℝ)/2 := by
  intro s hs
  by_contra hn
  obtain ⟨d,h₁,h₂⟩ := exists_between hcd
  have he := adapterFactorGap_excess G i L dec hs hn h₂
  have ht := logAverage_eventually_gt (he.mono fun _ hj => hj.le) h₁
  unfold BlockBound at good
  unfold BlockCeiling at upper
  obtain ⟨n,⟨N,hN⟩,hu,hgt⟩ := (good.and_eventually (upper.and ht)).exists
  obtain ⟨X,hX,hX'⟩ := (hN.and_eventually (hu N)).exists
  have hl : c + δ < logMoment (factorTerm L.factor) n -
      logMoment (fun j => criticalResolvent (G.data i) (oddAnchor j)) n := by
    rw [logMoment_sub]
    exact hgt
  linarith only [hl,hX,hX']

/-- Two sectors, only the original odd tests. Each comparison uses
one shared N and X within the finite sum. -/
theorem selected_iff_summed_blocks (C : DownwardProviders selectedFamilies)
    (G : OddReconstruction selectedFamilies.grand.nontrivialZero)
    (M : OddReconstruction selectedFamilies.motivic.marked.nontrivialZero)
    (A : ∀ i, Factorization (G.adapter.data i))
    (B : ∀ i, Factorization (M.adapter.data i))
    (ident : G.prime = selectedFamilies.grand.primeStatistic) :
    UNIVERSAL_RH selectedUniversal ↔
      (∀ i, BlockBound (factorTerm (A i).factor)
        (summedPrime (selectedFamilies.grand.primeStatistic i)) 1) ∧
      (∀ i, BlockBound (factorTerm (B i).factor) (summedPrime (M.prime i)) 1) := by
  rw [← ident]
  exact (selected_iff_grand_motivic C).trans
    (and_congr (forall_congr' fun i =>
      iff_blockBound G.adapter i (A i) (G.decomposition i) (G.summed_limit i)
        zero_lt_one (by norm_num))
      (forall_congr' fun i =>
        iff_blockBound M.adapter i (B i) (M.decomposition i) (M.summed_limit i)
          zero_lt_one (by norm_num)))

section Grand

variable (C : DownwardProviders selectedFamilies)
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : selectedFamilies.grand.Datum → GammaData)
    (expansion : ∀ i, GammaExpansion (G.data i) (A i))

include C cover dec expansion

/-- Only one-sided control is needed for the implication. -/
theorem selected_urh_of_block_ceilings
    (tests : ∀ i, ∃ c δ : ℝ, c + δ < 2 ∧
      BlockCeiling (G.data i) (mixedPrime (selectedFamilies.grand.primeStatistic i)) δ ∧
      BlockBound (factorTerm (A i).factor)
        (mixedPrime (selectedFamilies.grand.primeStatistic i)) c) :
    UNIVERSAL_RH selectedUniversal := by
  have hg : GRAND_RH selectedFamilies.grand := by
    intro i
    obtain ⟨c,δ,hcd,hu,h⟩ := tests i
    let L := (expansion i).toFactorization (G.analytic i).entire (dec i)
    exact line_of_block_ceiling G i L (dec i) hcd hu h
  exact (selected_iff_grand_motivic C).mpr ⟨hg,restrictRH cover hg⟩

/-- A direct single-test version. The block limits are sufficient,
without requesting a principal object or an operator model. -/
theorem selected_iff_gamma_blocks
    (lim : ∀ i, BlockLimit (G.data i) (mixedPrime (selectedFamilies.grand.primeStatistic i)))
    {c : ℝ} (hc : 0 < c) (hc2 : c < 2) :
    UNIVERSAL_RH selectedUniversal ↔
      ∀ i, BlockBound (factorTerm (A i).factor)
        (mixedPrime (selectedFamilies.grand.primeStatistic i)) c := by
  have iff_i (i : selectedFamilies.grand.Datum) :
      (∀ s, selectedFamilies.grand.nontrivialZero i s → s.re = (1:ℝ)/2) ↔
        BlockBound (factorTerm (A i).factor)
          (mixedPrime (selectedFamilies.grand.primeStatistic i)) c :=
    iff_blockBound G i ((expansion i).toFactorization (G.analytic i).entire (dec i))
      (dec i) (lim i) hc hc2
  constructor
  · intro hu i
    exact (iff_i i).mp (((selected_iff_grand_motivic C).mp hu).1 i)
  · intro h
    have hg : GRAND_RH selectedFamilies.grand := fun i => (iff_i i).mpr (h i)
    exact (selected_iff_grand_motivic C).mpr ⟨hg,restrictRH cover hg⟩

/-- Recover the direct block limit from the register's AHVRPNT route. -/
theorem selected_iff_ahvr_blocks {H : PrincipalAHVR} {P : PrincipalAHVRPNT}
    (E : AHVRPNTFamilyExtension G H P)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic) :
    UNIVERSAL_RH selectedUniversal ↔
      ∀ i, BlockBound (factorTerm (A i).factor)
        (mixedPrime (selectedFamilies.grand.primeStatistic i)) 1 := by
  refine selected_iff_gamma_blocks C cover G dec A expansion ?_ zero_lt_one (by norm_num)
  intro i
  rw [← ident]
  exact mixed_limit E i (dec i)

end Grand

/-- With the principal germ identified, the only block comparisons
required are for the other Grand indices. -/
theorem selected_iff_remaining_blocks (C : DownwardProviders selectedFamilies)
    (cover : ZeroCover selectedFamilies.motivic.marked (grandMarked selectedFamilies.grand))
    {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero} {H : PrincipalAHVR}
    (E : AHVRPNTFamilyExtension G H principalMomentPNT)
    (ident : E.primeStatistic = selectedFamilies.grand.primeStatistic)
    (dec : ∀ i j, ResolventDecomposition (G.data i) (oddAnchor j))
    (A : ∀ i, i ≠ E.principalIndex → Factorization (G.data i))
    (xi : XiGerm (G.data E.principalIndex) 0) :
    UNIVERSAL_RH selectedUniversal ↔
      ∀ i, ∀ h : i ≠ E.principalIndex, BlockBound (factorTerm (A i h).factor)
        (mixedPrime (selectedFamilies.grand.primeStatistic i)) 1 := by
  refine (selected_urh_iff_xi C cover E ident dec A xi).trans ?_
  rw [← ident]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  exact ((fromAHVRPNT E dec).iff_factor i (A i hi)).symm.trans
    (iff_blockBound G i (A i hi) (dec i) (mixed_limit E i (dec i)) zero_lt_one (by norm_num))

#print axioms logAverage_one_tendsto
#print axioms logAverage_fixed_limit
#print axioms logAverage_mono
#print axioms logAverage_eventually_gt
#print axioms logAverage_eventually_lt
#print axioms logAverage_tendsto
#print axioms AxisReadout.reciprocal_excess_eventual
#print axioms AxisReadout.iff_reciprocal
#print axioms AxisReadout.sparse_of_reciprocal_error
#print axioms AxisReadout.iff_reciprocal_mean
#print axioms selected_iff_reciprocal
#print axioms selected_iff_reciprocal_means
#print axioms adapterFactorGap_zero
#print axioms adapterFactorGap_excess
#print axioms blockTest
#print axioms blockTest_apply
#print axioms blockTest_nonneg
#print axioms blockTest_integral
#print axioms principal_block_statistic
#print axioms logMoment_sub
#print axioms logMoment_limit
#print axioms block_success
#print axioms blockBound_of_success
#print axioms principal_block_limit
#print axioms principal_block_estimate
#print axioms OddReconstruction.summed_limit
#print axioms mixed_limit
#print axioms blockBound_transfer
#print axioms iff_blockBound
#print axioms BlockLimit.ceiling
#print axioms line_of_block_ceiling
#print axioms selected_iff_summed_blocks
#print axioms selected_urh_of_block_ceilings
#print axioms selected_iff_gamma_blocks
#print axioms selected_iff_ahvr_blocks
#print axioms selected_iff_remaining_blocks

end Secondgen.Admission.OddURH

end
