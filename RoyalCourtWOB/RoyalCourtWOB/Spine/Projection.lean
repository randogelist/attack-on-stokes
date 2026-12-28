import RoyalCourtWOB.Spine.Reduction

/-!
Projecting real-coded finite digit tests with an internal family parameter.
Only the primitive projection schema is postulated for the intended class.
In particular the schema cannot take an arbitrary predicate on all reals
as a parameter. Each check has a finite window, including on witness rows.
-/

namespace RoyalCourtWOB.Codes

set_option autoImplicit false
noncomputable section

abbrev Tape := ℕ → Vertex
abbrev DigitTest := ℕ → ℕ → Vertex → Tape → Prop

def Windowed (P : DigitTest) : Prop :=
  ∀ k n : ℕ, ∃ d : ℕ, ∀ (x x' : Vertex) (y y' : Tape),
    (∀ j < d, x j = x' j) →
    (∀ i < d, ∀ j < d, y i j = y' i j) →
    (P k n x y ↔ P k n x' y')

def projectFamily (A : Family) (P : DigitTest) : Family :=
  fun s => ∃ (x : Vertex) (k : ℕ) (y : Tape), vertexCode x = s ∧
    (∀ i < k, A (vertexCode (y i))) ∧ (∀ n, P k n x y)

/-- One closure principle, independent of filters, graphs and forcing. -/
def ProjectionClosed (M : Z → Prop) : Prop :=
  ∀ A P, M (familyCode A) → Windowed P → M (familyCode (projectFamily A P))

def wordOf (s : Set ℕ) : Vertex := by
  classical
  exact fun n => decide (n ∈ s)

theorem code_word (s : Set ℕ) : vertexCode (wordOf s) = s := by
  classical
  ext n
  simp [vertexCode, wordOf]

theorem word_code (x : Vertex) : wordOf (vertexCode x) = x :=
  vertexCode_injective (code_word _)

def upwardTest : DigitTest :=
  fun k n x y => k = 1 ∧ (y 0 n = true → x n = true)

theorem upward_window : Windowed upwardTest := by
  intro k n
  refine ⟨n+1, ?_⟩
  intro x x' y y' hx hy
  unfold upwardTest
  rw [hx n (by omega), hy 0 (by omega) n (by omega)]

theorem project_upward (B : Family) :
    projectFamily B upwardTest = generated B := by
  funext s
  apply propext
  constructor
  · rintro ⟨x, k, y, he, hb, hp⟩
    have hk : k = 1 := (hp 0).1
    subst s
    exact ⟨vertexCode (y 0), hb 0 (by omega), fun n hn => (hp n).2 hn⟩
  · rintro ⟨t, ht, hsub⟩
    refine ⟨wordOf s, 1, fun _ => wordOf t, code_word s, ?_, ?_⟩
    · intro i _
      change B (vertexCode (wordOf t))
      rw [code_word]
      exact ht
    · intro n
      refine ⟨rfl, ?_⟩
      change n ∈ vertexCode (wordOf t) → n ∈ vertexCode (wordOf s)
      rw [code_word, code_word]
      exact fun hn => hsub hn

theorem ProjectionClosed.generated_mem {M : Z → Prop}
    (h : ProjectionClosed M) {B : Family} (hb : M (familyCode B)) :
    M (familyCode (generated B)) := by
  rw [← project_upward]
  exact h _ _ hb upward_window

def evaluationTest : DigitTest :=
  fun k n x y => k = 1 ∧ (y 0 n = true ↔ testColor n x)

theorem evaluation_window : Windowed evaluationTest := by
  intro k n
  obtain ⟨m, hm⟩ := testColor_window n
  refine ⟨n + m + 1, ?_⟩
  intro x x' y y' hx hy
  unfold evaluationTest
  rw [hy 0 (by omega) n (by omega), hm x x' (fun j hj => hx j (by omega))]

theorem project_evaluation (U : Family) :
    familyCode (projectFamily U evaluationTest) = colorCode (readColor U) := by
  unfold colorCode
  apply congrArg familyCode
  funext s
  apply propext
  constructor
  · rintro ⟨x, k, y, he, hb, hp⟩
    have hk : k = 1 := (hp 0).1
    have hy : vertexCode (y 0) = positiveTests x := Set.ext (fun n => (hp n).2)
    refine ⟨x, ?_, he⟩
    change U (positiveTests x)
    rw [← hy]
    exact hb 0 (by omega)
  · rintro ⟨x, hx, he⟩
    refine ⟨x, 1, fun _ => wordOf (positiveTests x), he, ?_, ?_⟩
    · intro i _
      change U (vertexCode (wordOf (positiveTests x)))
      rw [code_word]
      exact hx
    · intro n
      refine ⟨rfl, ?_⟩
      change n ∈ vertexCode (wordOf (positiveTests x)) ↔ n ∈ positiveTests x
      rw [code_word]

theorem ProjectionClosed.read_mem {M : Z → Prop} (h : ProjectionClosed M)
    {U : Family} (hu : M (familyCode U)) : M (colorCode (readColor U)) := by
  rw [← project_evaluation]
  exact h _ _ hu evaluation_window

end
end RoyalCourtWOB.Codes
