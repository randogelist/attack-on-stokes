import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03BlockTrace
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03BlockExample
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03BlockRecord
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03ClassificationCheck
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXHeckeGridCheck

/-!
# WX-03 / WX-I03. Whole blocks at the selected family

Both routes use a strip identification for each selected object.
Only the literal route requires successful containing lists. At a
common level a finite catalogue can supply those lists.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms

variable (M : BlockModel selectedFamilies.finiteHecke)

def selected_blocks (h : M.Supply) :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  M.shortest h

theorem selected_blocks_value (h : M.Supply) (d : LiteralDedekindValue) :
    (selected_blocks M h).dedekindValue d = d.val := rfl

theorem selected_blocks_minimal (h : M.Supply) (L : selectedFamilies.finiteHecke.Object)
    (P : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (hp : ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) :
    (selected_blocks M h).count L ≤ P.count L :=
  M.shortest_le h L P hp

theorem selected_blocks_cover (h : M.Supply) :
    ZeroCover selectedFamilies.finiteHecke.marked (dedekindMarked literalDedekindFamily) :=
  finiteHecke_zero_cover (selected_blocks M h)

def selected_catalogue {n : ℕ} [NeZero n] (hn : M.Fits n) (h : M.Complete hn) :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  selected_blocks M ((M.complete_iff hn).mp h)

theorem selected_catalogue_value {n : ℕ} [NeZero n] (hn : M.Fits n) (h : M.Complete hn)
    (d : LiteralDedekindValue) : (selected_catalogue M hn h).dedekindValue d = d.val := rfl

theorem selected_catalogue_count {n : ℕ} [NeZero n] (hn : M.Fits n) (h : M.Complete hn)
    (L : selectedFamilies.finiteHecke.Object) :
    (selected_catalogue M hn h).count L =
      (M.lengths hn L).min' (M.nonempty_lengths ((M.complete_iff hn).mp h) hn L) :=
  M.count_eq_min ((M.complete_iff hn).mp h) hn L

theorem selected_literal_iff_stages :
    (∃ P : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke,
      ∀ d : LiteralDedekindValue, P.dedekindValue d = d.val) ↔ M.Stages :=
  M.literal_iff.trans M.stages_iff.symm

def selected_stages (h : M.Stages) :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  selected_blocks M (M.stages_iff.mp h)

theorem selected_stages_value (h : M.Stages) (d : LiteralDedekindValue) :
    (selected_stages M h).dedekindValue d = d.val := rfl

theorem selected_stages_count (h : M.Stages) (L : selectedFamilies.finiteHecke.Object) :
    ∃ b : ℕ, ∀ t ≥ b, IsLeast (↑(M.atLevel t.factorial L) : Set ℕ) ((selected_stages M h).count L) :=
  M.stabilizes L (M.stages_iff.mp h)

def selected_block_record :
    FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke :=
  M.record

theorem selected_block_record_outside (d : LiteralDedekindValue) (s : ℂ)
    (h : (¬ ∃ L, (selected_block_record M).extension L = d) ∨ ¬ InCriticalStrip s) :
    (selected_block_record M).dedekindValue d s = d.val s :=
  M.record_outside d s h

include M in
theorem selected_block_record_cover :
    ZeroCover selectedFamilies.finiteHecke.marked (dedekindMarked literalDedekindFamily) :=
  finiteHecke_zero_cover (selected_block_record M)

section Roots

variable {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1)

include M h1 h2 h4 h5 h6 h7

theorem selected_root_blocks (h : M.Supply) : UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 (selected_blocks M h) h4 h5 h6 h7

theorem selected_root_block_record : UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 h2 (selected_block_record M) h4 h5 h6 h7

end Roots

section Orders

variable (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h2 : ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m)

include M h1 h2 rhoG GI orders

theorem selected_orders_blocks (h : M.Supply) : UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders ⟨h1, h2, selected_blocks M h⟩ rhoG GI orders

theorem selected_orders_block_record : UNIVERSAL_RH selectedUniversal :=
  WX05.selected_shared_of_orders ⟨h1, h2, selected_block_record M⟩ rhoG GI orders

end Orders

/-- This is the WX-03 argument of the joint grid, character and
matched-cell applications, with no change to their other arguments. -/
theorem selected_mixed_of_stages (h : M.Stages) : MixedSupply selectedFamilies.finiteHecke :=
  M.mixed_iff_stages.mpr h

theorem selected_joint_stages
    (D : ∀ g, GrandReadout.Completion (selectedFamilies.grand.nontrivialZero g))
    {d : WX01.GridSamples trivialHeckeSector} {a : WX01.GridSamples selectedFamilies.hecke}
    {b : WX01.GridSamples (WX01.GrandValues.ofCompletion (F := selectedFamilies.grand) D).family}
    (hg : WX01.JointGrids d a b) (h : M.Stages)
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  WX01.selected_joint_orders D hg (selected_mixed_of_stages M h) GI orders

#check BlockModel
#check BlockModel.Supply
#check BlockModel.Complete
#check BlockModel.spectrum
#check BlockModel.Stages
#check ExactCover.lengths
#check CountableStrip
#check CyclotomicZeros
#check selected_blocks
#check selected_catalogue
#check selected_stages
#check selected_block_record
#check selected_root_blocks
#check selected_root_block_record
#check selected_orders_blocks
#check selected_orders_block_record
#check selected_mixed_of_stages
#check selected_joint_stages

#print axioms ExactCover.indexed
#print axioms ExactCover.grouped_iff
#print axioms DirichletModel.asBlocks
#print axioms BlockModel.width_eq
#print axioms BlockModel.single_iff
#print axioms BlockModel.product_eq
#print axioms BlockModel.test
#print axioms BlockModel.field_degree
#print axioms BlockModel.passes_iff
#print axioms BlockModel.length_test
#print axioms BlockModel.size_bound
#print axioms BlockModel.length_bound
#print axioms BlockModel.shortest
#print axioms BlockModel.shortest_le
#print axioms BlockModel.literal_iff
#print axioms BlockModel.complete_iff
#print axioms BlockModel.count_eq_min
#print axioms BlockModel.literal_iff_complete
#print axioms BlockModel.mem_spectrum
#print axioms BlockModel.spectrum_eq
#print axioms BlockModel.level_dvd_iff
#print axioms BlockModel.catalogue_eq
#print axioms BlockModel.finite_iff
#print axioms BlockModel.mem_atLevel
#print axioms BlockModel.monotone
#print axioms BlockModel.length_at_iff
#print axioms BlockModel.persistent
#print axioms BlockModel.stages_iff
#print axioms BlockModel.stabilizes
#print axioms ClassCoefficients.character
#print axioms ClassCoefficients.at_prime
#print axioms ClassCoefficients.prime_for
#print axioms ClassCoefficients.full_log
#print axioms ClassCoefficients.field_count
#print axioms BlockModel.trace_of_length
#print axioms BlockModel.trace_iff
#print axioms BlockModel.mixed_iff
#print axioms BlockModel.mixed_iff_stages
#print axioms DirichletModel.mixed_iff
#print axioms Cyclotomic.multiple_zero
#print axioms Cyclotomic.distinct_levels
#print axioms ZeroAssignment.exists_of_cover
#print axioms ZeroAssignment.record_iff
#print axioms Label.zero_in_multiple
#print axioms BlockModel.countable_strip
#print axioms BlockModel.cyclotomic_zeros
#print axioms BlockModel.record
#print axioms BlockModel.record_count
#print axioms BlockModel.record_cover
#print axioms Pairs.two
#print axioms Pairs.complete
#print axioms Pairs.spectrum
#print axioms Pairs.example_at_five
#print axioms selected_blocks_value
#print axioms selected_blocks_minimal
#print axioms selected_blocks_cover
#print axioms selected_catalogue_value
#print axioms selected_catalogue_count
#print axioms selected_literal_iff_stages
#print axioms selected_stages_value
#print axioms selected_stages_count
#print axioms selected_block_record_outside
#print axioms selected_block_record_cover
#print axioms selected_root_blocks
#print axioms selected_root_block_record
#print axioms selected_orders_blocks
#print axioms selected_orders_block_record
#print axioms selected_mixed_of_stages
#print axioms selected_joint_stages

end Secondgen.Admission.OddURH.WX03

end
