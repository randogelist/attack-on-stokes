import NOWHERE_DENSE_SPECTRAL_SET.RemoteEndpoint
import BUGEAUD_DURAND.PrimeDFT
import BUGEAUD_DURAND.DonorPrecompile
import BTierLeanTreeMirror.NativeImports.Nativizer05.MeasureWindow
import BTierLeanTreeMirror.MMSM.PrefixTightness

/-! Native donor-only preassembly for the constructive KLM spine.
The actual Lebesgue measure is retained. The existing discrete coding laws
and DFT are not identified with a complete continuous exponential basis.
The R7 Fourier-moment repair and completeness remain separate. -/

set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open Set MeasureTheory
open scoped ENNReal Matrix

/-- Stable import of the exact native FRONTIER_WITNESS DFT Gram law. -/
theorem NDS_grid_gram (q : ℕ) [NeZero q] (u : ℝ) :
    (BugeaudDurand.PrimeDFT.fourier
      (BugeaudDurand.PrimeDFT.grid q u))ᴴ *
      BugeaudDurand.PrimeDFT.fourier
        (BugeaudDurand.PrimeDFT.grid q u) = 1 :=
  BugeaudDurand.PrimeDFT.gram_grid q u

/-- Stable import of the native finite-column energy preservation. -/
theorem NDS_grid_column_gram (q : ℕ) [NeZero q] (u : ℝ)
    (V : Matrix (Fin q) (Fin 1) ℂ) :
    (BugeaudDurand.PrimeDFT.fourier
      (BugeaudDurand.PrimeDFT.grid q u) * V)ᴴ *
      (BugeaudDurand.PrimeDFT.fourier
        (BugeaudDurand.PrimeDFT.grid q u) * V) = Vᴴ * V :=
  BugeaudDurand.PrimeDFT.BD_dft_column_gram q u V

/-- The project-native Measureman measure-window receiver retains the
same underlying measure through an antitone fusion. -/
theorem NDS_fusion_iInter_mass {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : ℕ → Set X) (hA : Antitone A)
    (hm : ∀ n, MeasurableSet (A n)) (hf : μ (A 0) ≠ ⊤)
    (c : ℝ≥0∞) (hc : ∀ n, c ≤ μ (A n)) :
    c ≤ μ (⋂ n, A n) := by
  rw [BTierLeanTreeMirror.NativeImports.Nativizer05.MeasureWindow.measure_iInter_antitone_nat
    hA (fun n => (hm n).nullMeasurableSet) ⟨0, hf⟩]
  exact le_iInf hc

/-- The R7 geometric carrier inherits the actual nowhere-dense enclosure,
measurability and positive lower Lebesgue mass. No Fourier conclusion. -/
theorem NDS_fusion_admissible {d : ℕ} (K : Set (Fin d → ℝ))
    (hK : Bornology.IsBounded K) (hnd : IsNowhereDense K)
    (A : ℕ → Set (Fin d → ℝ)) (hsub : A 0 ⊆ K) (hA : Antitone A)
    (hm : ∀ n, MeasurableSet (A n)) (hf : volume (A 0) ≠ ⊤)
    (c : ℝ≥0∞) (hc : 0 < c) (hmass : ∀ n, c ≤ volume (A n)) :
    Bornology.IsBounded (⋂ n, A n) ∧ MeasurableSet (⋂ n, A n) ∧
      IsNowhereDense (⋂ n, A n) ∧ 0 < volume (⋂ n, A n) := by
  have hs : (⋂ n, A n) ⊆ K := (iInter_subset A 0).trans hsub
  exact ⟨hK.subset hs, MeasurableSet.iInter hm, IsNowhereDense.mono hs hnd,
    hc.trans_le (NDS_fusion_iInter_mass volume A hA hm hf c hmass)⟩

-- The Royal Court and FRONTDOOR donors remain separate from Lebesgue mass.
#check NumberTheory.FrontdoorSpecialisation2.RoyalCourt.cs04_countable_fusion
#check NumberTheory.FrontdoorSpecialisation2.RoyalCourt.cs04_branch_limit
#check NumberTheory.Frontdoor.codeLaw_prefix_union_le
#check NumberTheory.Frontdoor.codingMeasure_grid_bound
#check NumberTheory.Frontdoor.hausdorffMeasure_pos_of_frostman_bound
#check BTierLeanTreeMirror.MMSM.infiniteBudget_null_of_prefixTightness
#check BTierLeanTreeMirror.NativeImports.Nativizer05.MeasureWindow.measure_iInter_antitone_nat

#print axioms NDS_grid_gram
#print axioms NDS_grid_column_gram
#print axioms NDS_fusion_iInter_mass
#print axioms NDS_fusion_admissible
#print axioms NumberTheory.FrontdoorSpecialisation2.RoyalCourt.cs04_countable_fusion
#print axioms NumberTheory.FrontdoorSpecialisation2.RoyalCourt.cs04_branch_limit
#print axioms NumberTheory.Frontdoor.codeLaw_prefix_union_le
#print axioms NumberTheory.Frontdoor.codingMeasure_grid_bound
#print axioms NumberTheory.Frontdoor.hausdorffMeasure_pos_of_frostman_bound
#print axioms BTierLeanTreeMirror.MMSM.infiniteBudget_null_of_prefixTightness

end NowhereDenseSpectralNative
