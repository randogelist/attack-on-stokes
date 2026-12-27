import LihWang.WX02.main
import LihWang.WX02.Spine.WordTables

/-! The integer replay is isolated from the short proofs in main.
The bridge from matrix polynomials to the integer tables is explicit. -/

namespace LihWang.WX02
open SixReplay
variable {n : ℕ}

def SixActive (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  RowSupport A 6 ∨ RowSupport A.transpose 6

/-- Only one orientation is needed. The two polynomial expansions apply
on disjoint ranges. They supply equalities of actual matrix averages. -/
def ReplayInputs : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 7 ≤ n → n < 180 →
    DS A → Positive A → RowSupport A 6 → ¬ FiniteTail A →
    ∃ R : Fin 6 → Fin n, (n < 10 → FiniteExpansion A R) ∧
      (10 ≤ n → MomentExpansion A R)

theorem signs_of_inputs (h : ReplayInputs) {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 7 ≤ n) (hA : DS A) (hp : Positive A) (hs : RowSupport A 6) : SixSigns A := by
  by_cases hf : FiniteTail A
  · exact (finiteTail_signs hA hf).2.2
  have hu : n < 180 := by
    apply lt_of_not_ge
    intro h180
    exact hf (Or.inr (Or.inr ⟨h180,hs⟩))
  obtain ⟨R,ha,hb⟩ := h n A hn hu hA hp hs hf
  exact signs_replay hA hn ha hb

theorem certificate_of_inputs (h : ReplayInputs) {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 7 ≤ n) (hA : DS A) (hp : Positive A) (hs : SixActive A) :
    SixCertificate A := by
  rcases hs with hs | hs
  · exact ⟨hn, Or.inl ⟨hs,signs_of_inputs h hn hA hp hs⟩⟩
  · have ht : Positive A.transpose := fun i j => hp j i
    exact ⟨hn, Or.inr ⟨hs,signs_of_inputs h hn (ds_transpose hA) ht hs⟩⟩

/-- Extend the finite replay to the boundary while keeping the same set of rows. -/
theorem six_active_of_inputs (h : ReplayInputs) {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 7 ≤ n) (hA : DS A) (hs : SixActive A) : HalfChord A := by
  apply halfChord_of_positive_blends (by omega) hA
  intro s hs0 _ hb hp
  apply chord_of_six hb
  apply certificate_of_inputs h hn hb hp
  rcases hs with ⟨I,hI,he⟩ | ⟨I,hI,he⟩
  · exact Or.inl ⟨I,hI,fun i hi j => (blend_uniform_iff A hs0.ne' i j).mpr (he i hi j)⟩
  · exact Or.inr ⟨I,hI,fun i hi j => (blend_uniform_iff A hs0.ne' j i).mpr (he i hi j)⟩

/-- Three, four and five controls respectively in orders 4, 5 and 6. -/
def SmallInputs : Prop :=
  ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), 4 ≤ n → n < 7 →
    DS A → Positive A → ¬ ThreeActive A → SmallSigns A

/-- This final comparison is only for at least seven active rows AND
at least seven active columns, outside the new quadratic cutoff. -/
def ComparisonInputs : Prop :=
  ∀ (m : ℕ) (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ), 7 ≤ m+1 →
    DS A → Positive A → ¬ SixActive A → ¬ TwelveRange A →
    ∃ S : Stages A, Alternatives S

theorem positive_of_split (hlow : SmallInputs) (hr : ReplayInputs) (hc : ComparisonInputs) :
    PositiveCoverage := by
  intro m A hn hA hp h3 h12 _
  by_cases h7 : 7 ≤ m+1
  · right
    by_cases h6 : SixActive A
    · exact Or.inl (certificate_of_inputs hr h7 hA hp h6)
    · exact Or.inr (hc m A h7 hA hp h6 h12)
  · exact Or.inl (hlow _ A hn (lt_of_not_ge h7) hA hp h3)

theorem main_split (hlow : SmallInputs) (hr : ReplayInputs) (hc : ComparisonInputs)
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) (hA : DS A)
    (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  main_positive (positive_of_split hlow hr hc) A hn hA α hl hu

/-- No frame, moment, or matrix expansion remains as input in this step.
The fixed table equalities are still a Lean obligation. -/
theorem replay_of_tables (T : TableIdentities) : ReplayInputs := by
  intro n A hn _ hA _ hs _
  obtain ⟨R,hR⟩ := exists_frame (by omega) hs
  exact ⟨R, fun hu => T.finite_expansion hn hu hA hR,
    fun hl => T.moment_expansion hl hA hR⟩

theorem six_margin_of_tables (T : TableIdentities)
    {A : Matrix (Fin n) (Fin n) ℝ} (hn : 7 ≤ n) (hA : DS A) (hs : RowSupport A 6)
    {t : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1/2) :
    scale A * t * (1-t) / 40000 ≤
      (1-t) * d n + t * A.permanent - line A t :=
  six_margin hn hA hs (T.signs hn hA hs) ht hu

theorem main_tables (hlow : SmallInputs) (T : TableIdentities) (hc : ComparisonInputs)
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) (hA : DS A)
    (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  main_split hlow (replay_of_tables T) hc A hn hA α hl hu

end LihWang.WX02
