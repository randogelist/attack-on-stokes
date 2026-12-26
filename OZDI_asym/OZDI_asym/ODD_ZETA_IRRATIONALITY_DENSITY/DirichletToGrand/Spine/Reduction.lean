import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandCharacters
import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXResidual
import LanglandsAssembly.GrandRHNativeAnalyticClosure

/-!
Remove factors covered by fixed finite lists of unitary Dirichlet twists.
Only the residual right-hand marks require an arithmetic estimate.
The list is chosen before the zero. No equality of prime statistics is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.DirichletToGrand

open LanglandsAssembly TheEndOfRH GrandReadout
open LanglandsAssembly.GrandRHArithmeticSkeleton
open LanglandsAssembly.GrandRHNativeAnalyticClosure

/-- Literal signature of the all-level Dirichlet endpoint in Statements. -/
abbrev FullDirichlet : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 →
      s.re = (1 : ℝ) / 2

theorem primitive_of_full (h : FullDirichlet) : DIRICHLET_GRH := by
  intro N _ χ _
  exact h N χ

/-- Inclusion suffices. For example, cancelling some zeros in a quotient
does not require a new presentation of the surviving zeros. -/
def Supported (Z : ℂ → Prop) : Prop :=
  ∃ (n : ℕ) (T : Fin n → WX01.DirichletTwist),
    ∀ s, Z s → ∃ i, characterMarks (T i) s

variable {Z : ℂ → Prop} {G : LanglandsFamily} {A : AutomorphicData}

theorem supported_of_presentation (p : CharacterPresentation Z) : Supported Z :=
  ⟨p.count, p.term, fun s => (p.marks s).mp⟩

theorem Supported.line (p : Supported Z) (hd : DIRICHLET_GRH) :
    ∀ s, Z s → s.re = (1 : ℝ) / 2 := by
  obtain ⟨n, T, h⟩ := p
  intro s hs
  obtain ⟨i, hi⟩ := h s hs
  exact (GrandReadout.Primitive.all_marks_iff.mpr hd)
    (T i).primitive (T i).shift s hi

/-- No analytic or automorphic data are needed for this first split. -/
theorem grand_iff_unsupported (hd : DIRICHLET_GRH) (G : LanglandsFamily) :
    TheEndOfRH.GRAND_RH G ↔
      ∀ g, ¬ Supported (G.nontrivialZero g) →
        ∀ s, G.nontrivialZero g s → s.re = (1 : ℝ) / 2 := by
  constructor
  · exact fun h g _ => h g
  · intro h g
    by_cases p : Supported (G.nontrivialZero g)
    · exact p.line hd
    · exact h g p

/-- The arithmetic factors may already include unitary twists.
Empty lists and repeated entries are allowed in both parts. -/
structure Row (A : AutomorphicData) where
  count : ℕ
  twist : Fin count → WX01.DirichletTwist
  size : ℕ
  factor : Fin size → A.Datum

def Row.marks (r : Row A) (s : ℂ) : Prop :=
  (∃ i, characterMarks (r.twist i) s) ∨
  (∃ i, NontrivialZero A (r.factor i) s)

/-- The forward map is needed only for right-hand marks on uncovered rows. -/
def Covers (G : LanglandsFamily) (A : AutomorphicData) (R : G.Datum → Row A) : Prop :=
  ∀ g, ¬ Supported (G.nontrivialZero g) →
    ∀ s, G.nontrivialZero g s → (1 : ℝ) / 2 < s.re → (R g).marks s

/-- Reverse inclusion is used only in proving necessity of the estimates. -/
def ReadsBack (G : LanglandsFamily) (A : AutomorphicData) (R : G.Datum → Row A) : Prop :=
  ∀ g, ¬ Supported (G.nontrivialZero g) →
    ∀ i, ¬ Supported (NontrivialZero A ((R g).factor i)) →
      ∀ s, NontrivialZero A ((R g).factor i) s → (1 : ℝ) / 2 < s.re →
        G.nontrivialZero g s

def ResidualBound (G : LanglandsFamily) (A : AutomorphicData) (R : G.Datum → Row A) : Prop :=
  ∀ g, ¬ Supported (G.nontrivialZero g) →
    ∀ i, ¬ Supported (NontrivialZero A ((R g).factor i)) →
      Subexponential (finitePrimeLaguerre A ((R g).factor i))

variable {R : G.Datum → Row A}

/-- A right-hand failure must persist at the very same point in an
uncovered factor. No arithmetic bound is used in this localization. -/
theorem locate (hd : DIRICHLET_GRH) (cover : Covers G A R)
    {g : G.Datum} {s : ℂ} (hs : G.nontrivialZero g s) (hr : (1 : ℝ) / 2 < s.re) :
    ¬ Supported (G.nontrivialZero g) ∧
      ∃ i, ¬ Supported (NontrivialZero A ((R g).factor i)) ∧
        NontrivialZero A ((R g).factor i) s := by
  have hg : ¬ Supported (G.nontrivialZero g) := fun p => hr.ne (p.line hd s hs).symm
  refine ⟨hg, ?_⟩
  rcases cover g hg s hs hr with ⟨i, hi⟩ | ⟨i, hi⟩
  · have he := (GrandReadout.Primitive.all_marks_iff.mpr hd)
      ((R g).twist i).primitive ((R g).twist i).shift s hi
    exact (hr.ne he.symm).elim
  · exact ⟨i, fun p => hr.ne (p.line hd s hi).symm, hi⟩

theorem obstruction (hd : DIRICHLET_GRH) (cover : Covers G A R)
    (P : PrimeCayleyContinuationInputs A)
    {g : G.Datum} {s : ℂ} (hs : G.nontrivialZero g s) (hr : (1 : ℝ) / 2 < s.re) :
    ¬ Supported (G.nontrivialZero g) ∧
      ∃ i, ¬ Supported (NontrivialZero A ((R g).factor i)) ∧
        NontrivialZero A ((R g).factor i) s ∧
        ¬ Subexponential (finitePrimeLaguerre A ((R g).factor i)) := by
  obtain ⟨hg, i, hi, hz⟩ := locate hd cover hs hr
  refine ⟨hg, i, hi, hz, ?_⟩
  intro h
  exact rightZeroFreeAt_of_taylorBound A _ P.taylorObstruction
    (subexponential_transfer
      (boundedDifference_of_exponentialTail A P.exponentialTail ((R g).factor i)) h) s hz hr

theorem grand_of_residual (hd : DIRICHLET_GRH)
    (mirror : ∀ g, ¬ Supported (G.nontrivialZero g) → ReflectLeft (G.nontrivialZero g))
    (cover : Covers G A R) (P : PrimeCayleyContinuationInputs A)
    (bound : ResidualBound G A R) : TheEndOfRH.GRAND_RH G := by
  apply (grand_iff_unsupported hd G).mpr
  intro g hg
  apply (mirror g hg).iff_no_right.mpr
  intro s hs hr
  obtain ⟨_, i, hi, _, bad⟩ := obstruction hd cover P hs hr
  exact bad (bound g hg i hi)

theorem residual_of_grand (back : ReadsBack G A R)
    (tail : ExponentialTail A) (control : NoRightZeroTaylorControl A)
    (h : TheEndOfRH.GRAND_RH G) : ResidualBound G A R := by
  intro g hg i hi
  have hz : RightZeroFreeAt A ((R g).factor i) := by
    intro s hs hr
    exact hr.ne (h g s (back g hg i hi s hs hr)).symm
  exact (subexponential_iff_of_boundedDifference
    (boundedDifference_of_exponentialTail A tail ((R g).factor i))).mp
      (control _ hz)

end Secondgen.Admission.OddURH.DirichletToGrand

end
