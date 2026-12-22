import TheEndOfRH.LiteratureRH.Descent.Independent22.main

/-! Negative controls for independence. Synthetic families test the
quantifiers of the interface. They make no assertion about the actual
arithmetic families or the truth of their literature conjectures. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.Checks
open LanglandsAssembly TheEndOfRH.RHAxioms

/-- All labels exist. The analytic function is the identity with a regular
zero at 0. Weight zero and weight one would both put that zero elsewhere. -/
def testFamily (w : ℝ) : CompletedFamily where
  Object := Unit
  value := fun _ z => z
  regular := fun _ _ => True
  weight := fun _ => w
  regular_analytic := fun _ _ _ => differentiableAt_id
  nonzero := fun _ => ⟨1, trivial, one_ne_zero⟩

def testPower : SymmetricPowerFamily where
  completed := testFamily 1
  exponent := fun _ => 1
  positive := fun _ => le_rfl
  weight_eq := fun _ => by simp [testFamily]

def testArtin : ArtinHolomorphyData where
  Object := Unit
  irreducibleNontrivial := fun _ => False
  eulerValue := fun _ _ => 1
  nonzero := fun _ => ⟨2, by norm_num, one_ne_zero⟩

def testWeil : WeilFamily where
  Object := Unit
  q := fun _ => 2
  degree := fun _ => 0
  eigenvalue := fun _ => 0
  q_ge_two := fun _ => le_rfl

/-- In this test the five aligned fields are exactly the selected ones. -/
def probe : Registry where
  finiteHecke := selectedFamilies.finiteHecke
  artin := selectedFamilies.artin
  artinHolomorphy := testArtin
  algebraicWeil := testFamily 0
  unitaryHecke := selectedFamilies.hecke
  symmetricPower := testPower
  ellipticTRCM := testFamily 1
  tensorAndTwists := testFamily 0
  modular := testFamily 0
  rankinSelberg := testFamily 0
  automorphic := testFamily 0
  grand := selectedFamilies.grand
  motivic := testFamily 0
  selberg := testFamily 0
  finiteFieldWeil := testWeil
  universal := selectedUniversal

theorem aligned : Alignment probe := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem wrongUnitary : ¬ (testFamily 0).UnitaryRH := by
  intro h
  have e := h.2.2 () 0 trivial rfl
  norm_num at e

theorem wrongLine (w : ℝ) (hw : 0 ≤ w) : ¬ (testFamily w).ZeroLine := by
  intro h
  have e := h.2 () 0 trivial rfl
  change (0 : ℂ).re = (w + 1) / 2 at e
  rw [Complex.zero_re] at e
  linarith

theorem wrongArtin : ¬ CX_RH08 testArtin := by
  intro h
  obtain ⟨_,hf⟩ := h.1
  exact hf

theorem wrongWeil : ¬ CX_RH21 testWeil := by
  intro h
  have e := h.2 ()
  simp [testWeil] at e

/-- These are precisely the slots with a free family parameter in their
individual main theorem. -/
def freeSlot : EndpointID → Prop
  | .rh08 | .rh09 | .rh12 | .rh13 | .rh14 | .rh15
  | .rh16 | .rh17 | .rh19 | .rh20 | .rh21 => True
  | _ => False

theorem rejected (i : EndpointID) (hi : freeSlot i) : ¬ Statement probe i := by
  cases i with
  | rh01 => exact False.elim hi
  | rh02 => exact False.elim hi
  | rh03 => exact False.elim hi
  | rh04 => exact False.elim hi
  | rh05 => exact False.elim hi
  | rh06 => exact False.elim hi
  | rh07 => exact False.elim hi
  | rh08 => exact wrongArtin
  | rh09 => exact wrongUnitary
  | rh10 => exact False.elim hi
  | rh11 => exact False.elim hi
  | rh12 => exact wrongLine 1 zero_le_one
  | rh13 => exact fun h => wrongLine 1 zero_le_one h.2
  | rh14 => exact wrongLine 0 le_rfl
  | rh15 => exact wrongUnitary
  | rh16 => exact wrongUnitary
  | rh17 => exact wrongUnitary
  | rh18 => exact False.elim hi
  | rh19 => exact wrongLine 0 le_rfl
  | rh20 => exact wrongUnitary
  | rh21 => exact wrongWeil
  | rh22 => exact False.elim hi

theorem no_default (hu : UNIVERSAL_RH selectedUniversal) (i : EndpointID)
    (hi : freeSlot i) : ¬ GapAt probe i :=
  fun h => rejected i hi (one probe i hu (aligned.atIndex i) h)

/-- A different experiment varies the family data, including the sectors
fixed in the previous test. It never rewrites selectedFamilies. -/
def noStrip : StripLFamily where
  Object := Empty
  value := fun x => Empty.elim x
  holomorphic := fun x => Empty.elim x
  nonzero := fun x => Empty.elim x

def noGrand : LanglandsFamily where
  Datum := Empty
  nontrivialZero := fun x => Empty.elim x
  primeStatistic := fun x => Empty.elim x
  zeroStatistic := fun x => Empty.elim x

def badOrder : ArtinOrderFamily where
  Object := Unit
  signedOrder := fun _ _ => 1

def altered (F : RHFamilyData) : RHFamilyData :=
  { F with grand := noGrand, hecke := noStrip, finiteHecke := noStrip,
           artin := badOrder, dedekind := literalDedekindFamily }

abbrev root (F : RHFamilyData) :=
  canonicalDownwardFamily literalDirichletFamily F

theorem cover (F : RHFamilyData) : ZeroCover (root (altered F)) (root F) := by
  refine taggedFamily_cover_of_components
    (downwardTagFamily literalDirichletFamily (altered F)) (root F) ?_
  intro t
  cases t with
  | original => exact canonicalOriginalCover literalDirichletFamily F
  | grand => exact fun x => Empty.elim x
  | generalHecke => exact fun x => Empty.elim x
  | representedDedekind => exact canonicalLiteralDedekindCover literalDirichletFamily F
  | literalDedekind => exact canonicalLiteralDedekindCover literalDirichletFamily F
  | finiteHecke => exact fun x => Empty.elim x
  | dirichlet => exact canonicalDirichletCover literalDirichletFamily F
  | motivic => exact canonicalMotivicCover literalDirichletFamily F

theorem badOrder_fails : ¬ CX_RH07 badOrder := by
  intro h
  have e := h.2 () (((1 : ℝ) / 4 : ℝ) : ℂ) (by norm_num [InCriticalStrip])
    (show (1 : ℤ) ≠ 0 from one_ne_zero)
  norm_num at e

/-- Even with a nonempty Artin carrier, signed-order support cannot be
suppressed uniformly over the abstract data. The other three failures
come from empty sectors. This does not decide the selected witnesses. -/
theorem no_uniform_carriers (hu : UNIVERSAL_RH selectedUniversal) :
    ∃ G : RHFamilyData, G.dedekind = literalDedekindFamily ∧
      UNIVERSAL_RH (root G) ∧ Nonempty G.artin.Object ∧
      ¬ CX_RH06 G.finiteHecke ∧ ¬ CX_RH07 G.artin ∧
      ¬ CX_RH10 G.hecke ∧ ¬ CX_RH18 G.grand := by
  have hn : ¬ Nonempty Empty := fun ⟨x⟩ => Empty.elim x
  exact ⟨altered selectedFamilies, rfl, restrictRH (cover selectedFamilies) hu, ⟨()⟩,
    fun h => hn h.1, badOrder_fails, fun h => hn h.1, fun h => hn h.1⟩

#print axioms rejected
#print axioms no_default
#print axioms no_uniform_carriers
end TheEndOfRH.LiteratureRH.Descent.Independent22.Checks
