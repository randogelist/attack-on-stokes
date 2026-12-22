import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.Independent22AHVR
import TheEndOfRH.LiteratureRH.Descent.Independent22.main
import TheEndOfRH.LiteratureRH.Descent.ArtinProviders

/-! Exact conditional tests for each registry slot.
Projection onto real parts forgets height. This permits a transfer
without proving that two unrelated zero sets have common ordinates.
The reverse implication uses the conclusion under test. It is a test of
logical strength, not a way to discharge a mathematical obligation. -/
set_option autoImplicit false
noncomputable section
namespace TheEndOfRH.LiteratureRH.Descent.Independent22.RealPart
open LanglandsAssembly TheEndOfRH.RHAxioms Secondgen.Admission.OddURH

def Hit (x : ℝ) : Prop :=
  ∃ (M : selectedUniversal.Object) (z : ℂ),
    selectedUniversal.nontrivialZero M z ∧ z.re = x

theorem hit_iff (hu : UNIVERSAL_RH selectedUniversal) (x : ℝ) :
    Hit x ↔ x = (1 : ℝ) / 2 := by
  constructor
  · rintro ⟨M,z,hz,e⟩
    exact e.symm.trans (hu M z hz)
  · intro hx
    obtain ⟨M,z,hz⟩ := Independent22AHVR.marked
    exact ⟨M,z,hz,(hu M z hz).trans hx.symm⟩

def Artin : Prop :=
  Nonempty selectedFamilies.artin.Object ∧
  ∀ L s, InCriticalStrip s → selectedFamilies.artin.signedOrder L s ≠ 0 → Hit s.re

def Completed (G : CompletedFamily) : Prop :=
  Nonempty G.Object ∧ ∀ L s, G.regular L s → G.value L s = 0 →
    Hit (s.re - G.weight L / 2)

def Unitary (G : CompletedFamily) : Prop :=
  Completed G ∧ ∀ L, G.weight L = 0

def Curves : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃ L Λ : ℂ → ℂ, IsEllipticCompletion E L Λ) ∧
    ∀ L Λ : ℂ → ℂ, IsEllipticCompletion E L Λ →
      ∀ s : ℂ, Λ s = 0 → Hit (s.re - 1 / 2)

def Power (S : SymmetricPowerFamily) : Prop := Completed S.completed

def WeightOne (G : CompletedFamily) : Prop := Completed G ∧ ∀ L, G.weight L = 1

theorem artin_iff (hu : UNIVERSAL_RH selectedUniversal) :
    Artin ↔ CX_RH07 selectedFamilies.artin :=
  ⟨fun h => ⟨h.1, fun L s hs hn => (hit_iff hu _).mp (h.2 L s hs hn)⟩,
   fun h => ⟨h.1, fun L s hs hn => (hit_iff hu _).mpr (h.2 L s hs hn)⟩⟩

theorem completed_iff (hu : UNIVERSAL_RH selectedUniversal) (G : CompletedFamily) :
    Completed G ↔ G.ZeroLine := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    intro L s hr hz
    have e := (hit_iff hu _).mp (h.2 L s hr hz)
    linarith
  · intro h
    refine ⟨h.1, ?_⟩
    intro L s hr hz
    apply (hit_iff hu _).mpr
    linarith [h.2 L s hr hz]

theorem unitary_iff (hu : UNIVERSAL_RH selectedUniversal) (G : CompletedFamily) :
    Unitary G ↔ G.UnitaryRH := by
  constructor
  · rintro ⟨p,w⟩
    refine ⟨p.1,w,?_⟩
    intro L s hr hz
    have e := (hit_iff hu _).mp (p.2 L s hr hz)
    simpa only [w L, zero_div, sub_zero] using e
  · rintro ⟨hne,w,h⟩
    refine ⟨⟨hne,?_⟩,w⟩
    intro L s hr hz
    apply (hit_iff hu _).mpr
    simpa only [w L, zero_div, sub_zero] using h L s hr hz

theorem weightOne_iff (hu : UNIVERSAL_RH selectedUniversal) (G : CompletedFamily) :
    WeightOne G ↔ CX_RH13 G :=
  ⟨fun h => ⟨h.2,(completed_iff hu G).mp h.1⟩,
    fun h => ⟨(completed_iff hu G).mpr h.2,h.1⟩⟩

theorem curves_iff (hu : UNIVERSAL_RH selectedUniversal) :
    Curves ↔ CX_RH11 := by
  constructor
  · intro h E he
    refine ⟨(h E he).1, ?_⟩
    intro L Λ hC s hz
    have e := (hit_iff hu _).mp ((h E he).2 L Λ hC s hz)
    linarith
  · intro h E he
    refine ⟨(h E he).1, ?_⟩
    intro L Λ hC s hz
    apply (hit_iff hu _).mpr
    linarith [(h E he).2 L Λ hC s hz]

/-- Retain all non-transfer conditions. -/
def Gap (R : Registry) : EndpointID → Prop
  | .rh07 => Artin
  | .rh09 => Unitary R.algebraicWeil
  | .rh11 => Curves
  | .rh12 => Power R.symmetricPower
  | .rh13 => WeightOne R.ellipticTRCM
  | .rh14 => Completed R.tensorAndTwists
  | .rh15 => Unitary R.modular
  | .rh16 => Unitary R.rankinSelberg
  | .rh17 => Unitary R.automorphic
  | .rh19 => Completed R.motivic
  | .rh20 => Unitary R.selberg
  | i => GapAt R i

theorem fromCompleted {G : CompletedFamily}
    (c : CompletedCover selectedUniversal G) : Completed G := by
  refine ⟨c.inhabited, ?_⟩
  intro L s hr hz
  obtain ⟨M,hM⟩ := c.cover L s hr hz
  exact ⟨M,s - ((G.weight L / 2 : ℝ) : ℂ),hM, by simp only [Complex.sub_re, Complex.ofReal_re]⟩

theorem fromUnitary {G : CompletedFamily} (p : UnitaryCover selectedUniversal G) :
    Unitary G := ⟨fromCompleted p.completed,p.weight_zero⟩

theorem fromCurves (p : EllipticCover selectedUniversal) : Curves := by
  intro E he
  refine ⟨p.existsCompletion E he, ?_⟩
  intro L Λ hC s hz
  obtain ⟨M,hM⟩ := p.cover E he L Λ hC s hz
  exact ⟨M,s - ((1 / 2 : ℝ) : ℂ),hM, by simp only [Complex.sub_re, Complex.ofReal_re]⟩

theorem fromArtin (p : RH07.Gap) : Artin := by
  refine ⟨p.1, ?_⟩
  intro L s hs hn
  obtain ⟨M,hM⟩ := p.2 L s hs hn
  exact ⟨M,s,hM,rfl⟩

/-- No URH premise is needed to forget an ordinate. -/
theorem forget (R : Registry) (i : EndpointID) : GapAt R i → Gap R i := by
  intro h
  cases i with
  | rh01 => exact h
  | rh02 => exact h
  | rh03 => exact h
  | rh04 => exact h
  | rh05 => exact h
  | rh06 => exact h
  | rh07 => exact fromArtin h
  | rh08 => exact h
  | rh09 => exact fromUnitary h
  | rh10 => exact h
  | rh11 => exact fromCurves h
  | rh12 => exact fromCompleted h
  | rh13 => exact ⟨fromCompleted h.1,h.2⟩
  | rh14 => exact fromCompleted h
  | rh15 => exact fromUnitary h
  | rh16 => exact fromUnitary h
  | rh17 => exact fromUnitary h
  | rh18 => exact h
  | rh19 => exact fromCompleted h
  | rh20 => exact fromUnitary h
  | rh21 => exact h
  | rh22 => exact h

/-- An exact criterion under URH with only the identification of this slot. -/
theorem gap_iff (R : Registry) (i : EndpointID) (hu : UNIVERSAL_RH selectedUniversal)
    (m : MatchAt R i) : Gap R i ↔ Statement R i := by
  cases i with
  | rh01 => exact ⟨fun _ => RH01.main hu, fun _ => True.intro⟩
  | rh02 => exact ⟨fun _ => RH02.main hu, fun _ => True.intro⟩
  | rh03 => exact RH03.gap_iff hu
  | rh04 => exact RH04.gap_iff hu
  | rh05 => exact RH05.gap_iff hu
  | rh06 =>
    change R.finiteHecke = selectedFamilies.finiteHecke at m
    change RH06.Gap ↔ CX_RH06 R.finiteHecke
    rw [m]
    exact RH06.gap_iff hu
  | rh07 =>
    change R.artin = selectedFamilies.artin at m
    change Artin ↔ CX_RH07 R.artin
    rw [m]
    exact artin_iff hu
  | rh08 => exact ArtinProviders.provider_iff (A := R.artinHolomorphy) hu
  | rh09 => exact unitary_iff hu R.algebraicWeil
  | rh10 =>
    change R.unitaryHecke = selectedFamilies.hecke at m
    change RH10.Gap ↔ CX_RH10 R.unitaryHecke
    rw [m]
    exact RH10.gap_iff hu
  | rh11 => exact curves_iff hu
  | rh12 => exact completed_iff hu R.symmetricPower.completed
  | rh13 => exact weightOne_iff hu R.ellipticTRCM
  | rh14 => exact completed_iff hu R.tensorAndTwists
  | rh15 => exact unitary_iff hu R.modular
  | rh16 => exact unitary_iff hu R.rankinSelberg
  | rh17 => exact unitary_iff hu R.automorphic
  | rh18 =>
    change R.grand = selectedFamilies.grand at m
    change RH18.Gap ↔ CX_RH18 R.grand
    rw [m]
    exact RH18.gap_iff hu
  | rh19 => exact completed_iff hu R.motivic
  | rh20 => exact unitary_iff hu R.selberg
  | rh21 => exact (Independent22AHVR.rh21_iff R.finiteFieldWeil hu).trans ProviderRH21.descent.symm
  | rh22 =>
    change R.universal = selectedUniversal at m
    change True ↔ CX_RH22 R.universal
    rw [m]
    exact ⟨fun _ => RH22.main hu, fun _ => True.intro⟩

/-- Only RH05 is needed for simultaneous field coverage. -/
structure Shared (R : Registry) : Prop where
  rh05 : Gap R .rh05
  rh06 : Gap R .rh06
  rh07 : Gap R .rh07
  rh08 : Gap R .rh08
  rh09 : Gap R .rh09
  rh10 : Gap R .rh10
  rh11 : Gap R .rh11
  rh12 : Gap R .rh12
  rh13 : Gap R .rh13
  rh14 : Gap R .rh14
  rh15 : Gap R .rh15
  rh16 : Gap R .rh16
  rh17 : Gap R .rh17
  rh18 : Gap R .rh18
  rh19 : Gap R .rh19
  rh20 : Gap R .rh20
  rh21 : Gap R .rh21

theorem all_gaps {R : Registry} (s : Shared R) : ∀ i, Gap R i := by
  have allK : RH05.Gap := s.rh05
  intro i
  cases i with
  | rh01 => exact True.intro
  | rh02 => exact True.intro
  | rh03 => exact fun K _ _ _ => allK K
  | rh04 => exact fun K _ _ _ => allK K
  | rh05 => exact s.rh05
  | rh06 => exact s.rh06
  | rh07 => exact s.rh07
  | rh08 => exact s.rh08
  | rh09 => exact s.rh09
  | rh10 => exact s.rh10
  | rh11 => exact s.rh11
  | rh12 => exact s.rh12
  | rh13 => exact s.rh13
  | rh14 => exact s.rh14
  | rh15 => exact s.rh15
  | rh16 => exact s.rh16
  | rh17 => exact s.rh17
  | rh18 => exact s.rh18
  | rh19 => exact s.rh19
  | rh20 => exact s.rh20
  | rh21 => exact s.rh21
  | rh22 => exact True.intro

/-- Equality of logical strength for the joint problem.
The implication from the catalogue reads URH from RH22. -/
theorem joint (R : Registry) (m : Alignment R) :
    AllStatements R ↔ UNIVERSAL_RH selectedUniversal ∧ Shared R := by
  constructor
  · intro h
    have hu : CX_RH22 R.universal := h .rh22
    rw [m.universal] at hu
    have p (i : EndpointID) : Gap R i := (gap_iff R i hu.2 (m.atIndex i)).mpr (h i)
    exact ⟨hu.2, ⟨p .rh05, p .rh06, p .rh07, p .rh08, p .rh09, p .rh10, p .rh11, p .rh12,
      p .rh13, p .rh14, p .rh15, p .rh16, p .rh17, p .rh18, p .rh19, p .rh20, p .rh21⟩⟩
  · rintro ⟨hu,s⟩ i
    exact (gap_iff R i hu (m.atIndex i)).mp (all_gaps s i)

#print axioms hit_iff
#print axioms forget
#print axioms gap_iff
#print axioms joint
end TheEndOfRH.LiteratureRH.Descent.Independent22.RealPart
