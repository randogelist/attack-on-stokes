import TheEndOfRH.LiteratureRH.Descent.UnitaryTwists

set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.RationalGrand
open LanglandsAssembly CanonicalProviders UnitaryTwists

/-- Finite nonempty products of real norm twists of completed primitive
Dirichlet factors. Regularity excludes every constituent pole. -/
structure Block where
  n : ℕ
  D : Fin (n+1) → PrimitiveDirichletFactor
  frequency : Fin (n+1) → ℝ

def regular (b : Block) (s : ℂ) : Prop :=
  ∀ i, ProviderRH09.family.regular (b.D i) (shift (b.frequency i) s)

def completed (b : Block) (s : ℂ) : ℂ :=
  ∏ i, ProviderRH09.completed (b.D i) (shift (b.frequency i) s)

def marked (b : Block) (s : ℂ) : Prop := regular b s ∧ completed b s = 0

def rationalBlock : Block :=
  ⟨0, fun _ => ProviderRH10.levelOne, fun _ => 0⟩

theorem support (b : Block) (s : ℂ) (h : marked b s) :
    ∃ i, literalDirichletFamily.nontrivialZero (b.D i) (shift (b.frequency i) s) := by
  obtain ⟨hr, hz⟩ := h
  unfold completed at hz
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
  letI := (b.D i).nonzero
  exact ⟨i, ProviderRH09.support (b.D i).primitive _ (hr i).1 (hr i).2 hi⟩

theorem line (h : CX_RH02) (b : Block) (s : ℂ) (hz : marked b s) :
    s.re = (1 : ℝ) / 2 := by
  obtain ⟨i, hi⟩ := support b s hz
  have he := DirichletProductTransfer.primitive h (b.D i) (shift (b.frequency i) s) hi
  simpa only [re_shift] using he

/-- The Grand zero predicate does not use either statistic. Both are left arbitrary. -/
def family (p : Block → ℕ → TestFunction → ℝ) (z : Block → TestFunction → ℝ) :
    LanglandsFamily where
  Datum := Block
  nontrivialZero := marked
  primeStatistic := p
  zeroStatistic := z

theorem triple (F : RHFamilyData) (hu : UNIVERSAL_RH (root F))
    (p : Block → ℕ → TestFunction → ℝ) (z : Block → TestFunction → ℝ) :
    CX_RH06 DirichletAllLevels.allLevels ∧
    CX_RH10 (twists DirichletAllLevels.allLevels) ∧ CX_RH18 (family p z) := by
  have h := (direct F hu).2.1
  exact ⟨DirichletProductTransfer.levels_iff.mpr h, rational_iff.mpr h,
    ⟨rationalBlock⟩, line h⟩

#print axioms support
#print axioms line
#print axioms triple
end TheEndOfRH.LiteratureRH.Descent.RationalGrand
