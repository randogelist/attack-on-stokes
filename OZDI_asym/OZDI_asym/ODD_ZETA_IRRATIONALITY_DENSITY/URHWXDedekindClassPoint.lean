import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassGamma
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXDedekindClassCheck

/-!
# WX-02. One polynomial value in the data already fixed by WX-01

For the selected lifts only the absence of a Grand mark at s = 1
is needed here. This local condition follows independently from the
Grand sparse budget with its readout, or from the WX-06 image contract.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX02.ClassTest

open LanglandsAssembly TheEndOfRH TheEndOfRH.RHAxioms
open LanglandsAssembly.PoissonLelongTopLevel

def NoOne : Prop := ∀ g, ¬ selectedFamilies.grand.nontrivialZero g 1

theorem noOne_of_image (GI : WX06.GrandImage) : NoOne :=
  fun g hg => GI.no_right g 1 hg (by norm_num)

theorem noOne_of_sparse {bG fG aG : selectedFamilies.grand.Datum → ℕ → ℝ}
    (h4 : ∀ g, AxisReadout (selectedFamilies.grand.nontrivialZero g) (bG g) (fG g) (aG g))
    (h6 : ∀ g, ∀ J : ℕ, ∃ j ≥ J, bG g j * (fG g j - aG g j) ≤ 1) : NoOne :=
  fun g hg => ((h4 g).sparse_iff_no_right.mp (h6 g)) 1 hg (by norm_num)

theorem half_nonzero (G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero)
    (g : selectedFamilies.grand.Datum) (hg : ¬ selectedFamilies.grand.nontrivialZero g 1) :
    (G.data g).F (1/2) ≠ 0 := by
  intro hz
  obtain ⟨ρ, hρ, he⟩ := G.no_extra_zeros g (1/2) hz
  have hc : PoissonLelong.center ρ = ρ - 1/2 := by
    apply Complex.ext <;> norm_num [PoissonLelong.center]
  have hr : ρ = 1 := calc
    ρ = (ρ - 1/2) + 1/2 := (sub_add_cancel _ _).symm
    _ = 1/2 + 1/2 := by rw [← hc, ← he]
    _ = 1 := by norm_num
  exact hg (hr ▸ hρ)

variable {G : GlobalPLSIAdapter selectedFamilies.grand.nontrivialZero}
    (S : WX01.SampledLifts selectedFamilies.hecke selectedFamilies.grand G)

def selectedRow (L : selectedFamilies.hecke.Object) : Row selectedFamilies.hecke where
  label := L
  standard := (S.liftL L).standard
  regular := (S.liftL L).regular
  coeff := (S.liftL L).coeff
  expansion := (S.liftL L).series
  omissions := (S.liftL L).omissions

def selectedBoundary (L : selectedFamilies.hecke.Object) : Boundary (selectedRow S L).standard :=
  liftBoundary (S.liftL L) (G.analytic (S.datum L)).entire

theorem selected_nonzero (L : selectedFamilies.hecke.Object)
    (hg : ¬ selectedFamilies.grand.nontrivialZero (S.datum L) 1) :
    (selectedBoundary S L).T 1 ≠ 0 :=
  cleared_ne_zero (W := (G.data (S.datum L)).F) (A := (S.liftL L).gamma)
    (S.liftL L).shifts (half_nonzero G (S.datum L) hg)

variable {K : Type} [Field K] [NumberField K] {L : selectedFamilies.hecke.Object}

theorem point_iff (hg : ¬ selectedFamilies.grand.nontrivialZero (S.datum L) 1)
    (ha : Approx K (S.liftL L).coeff) :
    Pass K (S.liftL L).coeff ↔ (S.liftL L).gamma.polynomial.eval (1/2) = 0 := by
  rw [← shiftedPoly_one]
  exact (selectedRow S L).pass_iff_zero (selectedBoundary S L) (selected_nonzero S L hg) ha

theorem left_iff (hg : ¬ selectedFamilies.grand.nontrivialZero (S.datum L) 1)
    (ha : Approx K (S.liftL L).coeff) :
    Pass K (S.liftL L).coeff ↔ ¬ FiniteLeft (selectedFamilies.hecke.value L) :=
  (selectedRow S L).pass_iff_left (selectedBoundary S L) (selected_nonzero S L hg) ha

/-- This extra check rules out a multiple root in a passing lift. -/
theorem point_simple (hg : ¬ selectedFamilies.grand.nontrivialZero (S.datum L) 1)
    (ha : Approx K (S.liftL L).coeff) (hz : (S.liftL L).gamma.polynomial.eval (1/2) = 0) :
    (S.liftL L).gamma.polynomial.derivative.eval (1/2) ≠ 0 := by
  obtain ⟨χ, hc⟩ := (approx_iff_member K _).mp ha
  have he := derivative_formula (S.liftL L) (G.analytic (S.datum L)).entire hz
    ((selectedRow S L).scaled_tendsto hc)
  exact left_ne_zero_of_mul (ne_of_eq_of_ne he.symm (selected_nonzero S L hg))

/-- The arithmetic fit can be supplied by multiplicative weights equal
to one on principal ideals. The polynomial is part of the same lift. -/
def PolynomialRows : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ L, Approx K (S.liftL L).coeff ∧ (S.liftL L).gamma.polynomial.eval (1/2) = 0

def LeftRows : Prop :=
  ∀ (K : Type) [Field K] [NumberField K], Nonempty (DedekindContinuation K) →
    ∃ L, Approx K (S.liftL L).coeff ∧ ¬ FiniteLeft (selectedFamilies.hecke.value L)

theorem polynomial_iff_shared (hg : NoOne) : PolynomialRows S ↔ Shared S := by
  constructor
  · intro h K f nf hK
    obtain ⟨L, ha, hp⟩ := h K hK
    exact ⟨L, ha, (point_iff S (L := L) (hg (S.datum L)) ha).mpr hp⟩
  · intro h K f nf hK
    obtain ⟨L, ha, hp⟩ := h K hK
    exact ⟨L, ha, (point_iff S (L := L) (hg (S.datum L)) ha).mp hp⟩

theorem left_iff_shared (hg : NoOne) : LeftRows S ↔ Shared S := by
  constructor
  · intro h K f nf hK
    obtain ⟨L, ha, hp⟩ := h K hK
    exact ⟨L, ha, (left_iff S (L := L) (hg (S.datum L)) ha).mpr hp⟩
  · intro h K f nf hK
    obtain ⟨L, ha, hp⟩ := h K hK
    exact ⟨L, ha, (left_iff S (L := L) (hg (S.datum L)) ha).mp hp⟩

theorem polynomial_products (hg : NoOne) (h : PolynomialRows S) : S.Products :=
  shared_products G S ((polynomial_iff_shared S hg).mp h)

#print axioms noOne_of_image
#print axioms noOne_of_sparse
#print axioms half_nonzero
#print axioms point_iff
#print axioms left_iff
#print axioms point_simple
#print axioms polynomial_iff_shared
#print axioms left_iff_shared
#print axioms polynomial_products

end Secondgen.Admission.OddURH.WX02.ClassTest

end
