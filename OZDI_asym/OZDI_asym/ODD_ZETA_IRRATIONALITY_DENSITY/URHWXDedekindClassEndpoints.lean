import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassPoint

/-!
# WX-02. Tests and selected applications of the class mean

The independent mean and residue tests require no Grand data for h2.
For fixed WX-01 lifts the polynomial and strip tests use just the
absence of a Grand mark at one. Both existing root routes supply that
fact from their Grand inputs before the two covers are assembled.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open Filter LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel
open scoped Topology

theorem trivial_means : Means trivialHeckeSector :=
  (means_iff _).mpr trivial_supply

theorem trivial_residues : Residues trivialHeckeSector :=
  (residues_iff _).mpr trivial_supply

/-- A new coefficient sequence at each N can fit perfectly through N
and have a large mean, while failing to have any class model. -/
theorem one_fit_fails (K : Type) [Field K] [NumberField K] :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop, ∃ a : ℕ → ℂ,
      Fits K a N ∧ ε ≤ ‖mean a N‖ ∧ ¬ Member K a := by
  let χ : ClassCharacter K := 1
  have hn := (mainTerm_ne_zero_iff χ).mpr rfl
  have hp := norm_pos_iff.mpr hn
  refine ⟨‖mainTerm χ‖ / 2, half_pos hp, ?_⟩
  have ht := (mean_tendsto χ).norm.eventually_const_lt (half_lt_self hp)
  filter_upwards [ht, eventually_ge_atTop (cutoff K)] with N hN hB
  let a (n : ℕ) := coefficient χ n + if n = N + 1 then 1 else 0
  have he (n : ℕ) (h : n ≤ N) : a n = coefficient χ n := by
    simp [a, show n ≠ N + 1 by omega]
  have hmean : mean a N = mean (coefficient χ) N := by
    unfold mean
    exact congrArg (fun z : ℂ => z / (N : ℂ))
      (Finset.sum_congr rfl fun n h => he n (Finset.mem_Icc.mp h).2)
  have hs : sample a (cutoff K) = sample (coefficient χ) (cutoff K) := by
    refine Finset.sum_congr rfl fun n h => ?_
    rw [he n ((Finset.mem_Icc.mp h).2.trans hB)]
  have hlarge : ‖mainTerm χ‖ / 2 ≤ ‖mean a N‖ := by
    rw [hmean]
    exact hN.le
  refine ⟨a, ⟨χ, ?_⟩, hlarge, ?_⟩
  · have hzero : error a (coefficient χ) N = 0 := by
      refine Finset.sum_eq_zero fun n h => ?_
      rw [he n (Finset.mem_Icc.mp h).2, sub_self, norm_zero]
    rw [hzero]
    positivity
  · intro hm
    have hpass : Pass K a := by
      rw [Pass, (ideal_counts K).sample_eq, hs]
      exact lt_add_of_pos_right _ (margin_pos K)
    have hdiff := (checked_iff K _).mp ⟨hm, hpass⟩ (N + 1) (Nat.succ_ne_zero _)
    rw [ideal_counts K _ (Nat.succ_ne_zero N)] at hdiff
    simpa [a, χ] using hdiff

theorem selected_mean_h2 (h : Means selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  selected_class_h2 ((means_iff _).mp h)

theorem selected_residue_h2 (h : Residues selectedFamilies.hecke) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  selected_class_h2 ((residues_iff _).mp h)

def selected_mean_providers
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h : Means selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies :=
  selected_class_providers h1 ((means_iff _).mp h) h3

theorem selected_mean_root
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h1 : ZeroCover selectedFamilies.hecke.marked (grandMarked selectedFamilies.grand))
    (h : Means selectedFamilies.hecke)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  selected_b_tier_root h1 (selected_mean_h2 h) h3 h4 h5 h6 h7

section Sampled

variable (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (S : WX01.SampledLifts selectedFamilies.hecke selectedFamilies.grand G)

include G S

theorem selected_point_h2 (hg : NoOne) (h : PolynomialRows S) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  S.hecke_of_products (polynomial_products S hg h)

theorem selected_left_h2 (hg : NoOne) (h : LeftRows S) :
    ZeroCover (dedekindMarked literalDedekindFamily) selectedFamilies.hecke.marked :=
  S.hecke_of_products (shared_products G S ((left_iff_shared S hg).mp h))

def selected_point_providers (hg : NoOne) (h : PolynomialRows S)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke) :
    DownwardProviders selectedFamilies :=
  WX01.selected_finite_providers G S (polynomial_products S hg h) h3

theorem selected_point_root
    {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    {bM fM aM : selectedFamilies.motivic.marked.Object → ℕ → ℝ}
    (h : PolynomialRows S)
    (h3 : FiniteHeckeDedekindProduct literalDedekindFamily selectedFamilies.finiteHecke)
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h5 : ∀ m, AxisReadout (selectedFamilies.motivic.marked.nontrivialZero m) (bM m) (fM m) (aM m))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1)
    (h7 : ∀ m, ∀ J : ℕ, ∃ j ≥ J, bM m j * (fM m j - aM m j) ≤ 1) :
    UNIVERSAL_RH selectedUniversal :=
  WX01.selected_finite_root G S
    (polynomial_products S (noOne_of_sparse h4 h6) h) h3 h4 h5 h6 h7

theorem selected_shared_of_points (h : PolynomialRows S)
    (lists : WX03.OutsideLevels selectedFamilies.finiteHecke)
    (rhoG : ∀ g, ReflectLeft (selectedFamilies.grand.nontrivialZero g))
    (GI : WX06.GrandImage) (orders : ∀ m, WX05.OrderCase m) :
    UNIVERSAL_RH selectedUniversal :=
  selected_shared_of_classes G S ((polynomial_iff_shared S (noOne_of_image GI)).mp h)
    lists rhoG GI orders

end Sampled

#check @selected_mean_h2
#check @selected_residue_h2
#check @selected_mean_providers
#check @selected_mean_root
#check @selected_point_h2
#check @selected_left_h2
#check @selected_point_providers
#check @selected_point_root
#check @selected_shared_of_points
#print axioms trivial_means
#print axioms trivial_residues
#print axioms one_fit_fails
#print axioms selected_mean_h2
#print axioms selected_residue_h2
#print axioms selected_mean_providers
#print axioms selected_mean_root
#print axioms selected_point_h2
#print axioms selected_left_h2
#print axioms selected_point_providers
#print axioms selected_point_root
#print axioms selected_shared_of_points

end Secondgen.Admission.OddURH.WX02.ClassTest

end
