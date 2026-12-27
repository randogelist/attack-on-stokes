import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX40
import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX38

/-! BX41. Finite-product descent, search certificates and the initial
sample. No assertion about runtime or a uniform algorithm for Grand
marks is needed for these equivalences. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next
open Filter Topology
open scoped Classical

def familyLine {α : Type*} (strip : ℂ → Prop) (F : α → ℂ → ℂ) : Prop :=
  ∀ a z, strip z → F a z = 0 → z.re = 1/2

/-- Apply finite abelian factorization on the open strip. The index i
runs over characters modulo q, the label is the primitive inducer. -/
theorem cyclotomic_descent {K χ ι : Type*} (strip : ℂ → Prop)
    (Z : K → ℂ → ℂ) (L : χ → ℂ → ℂ) (cyclo : ℕ → K)
    (chars : ℕ → Finset ι) (label : ℕ → ι → χ)
    (factor : ∀ q, 0 < q → ∀ z, strip z →
      Z (cyclo q) z = ∏ i ∈ chars q, L (label q i) z)
    (occurs : ∀ c, ∃ q, 0 < q ∧ ∃ i ∈ chars q, label q i = c) :
    familyLine strip Z → familyLine strip L := by
  intro hd c z hz hzero
  obtain ⟨q, hq, i, hi, he⟩ := occurs c
  apply hd (cyclo q) z hz
  rw [factor q hq z hz]
  apply Finset.prod_eq_zero hi
  rw [he, hzero]

/-- The presented-part split is a named input. The character premise
of that split is discharged by descent from the Dedekind conjunct. -/
theorem selected_iff (U D C G H F M : Prop)
    (necessary : U → D) (descent : D → C)
    (presented : C → (U ↔ D ∧ G ∧ H ∧ F ∧ M)) :
    U ↔ D ∧ G ∧ H ∧ F ∧ M := by
  constructor
  · intro hu
    exact (presented (descent (necessary hu))).mp hu
  · intro hr
    exact (presented (descent hr.1)).mpr hr

/-- j indexes fields and i indexes admissible square/radius tuples.
The verifier returns the first successful certificate at a finite time.
The two machine hypotheses express validity and exhaustive search. -/
structure FieldSearch where
  line : ℕ → Prop
  square : ℕ → ℕ → Winding.Square
  chart_sound : ∀ j i, 0 < (square j i).zeros → ¬ line j
  isolate : ∀ j, ¬ line j → ∃ i, 0 < (square j i).zeros ∧
    ∃ η : ℝ, 0 < η ∧ ∀ z ∈ (square j i).boundary, η ≤ ‖(square j i).f z‖
  halt : ℕ → ℕ → Bool
  valid : ∀ j t, halt j t = true → ∃ i n h, (square j i).passes n h
  exhaustive : ∀ j i n h, (square j i).passes n h → ∃ t, halt j t = true

namespace FieldSearch
variable (A : FieldSearch)

def allLine : Prop := ∀ j, A.line j

theorem line_iff_nonhalting (j : ℕ) :
    A.line j ↔ ¬ ∃ t, A.halt j t = true := by
  rw [Winding.no_certificate_iff (A.square j) (A.line j) (A.chart_sound j) (A.isolate j)]
  constructor
  · rintro h ⟨t, ht⟩
    exact h (A.valid j t ht)
  · rintro h ⟨i, n, k, hp⟩
    exact h (A.exhaustive j i n k hp)

theorem allLine_iff_nonhalting :
    A.allLine ↔ ¬ ∃ j t, A.halt j t = true := by
  constructor
  · rintro hl ⟨j, t, ht⟩
    exact (A.line_iff_nonhalting j).mp (hl j) ⟨t, ht⟩
  · intro h j
    exact (A.line_iff_nonhalting j).mpr (fun ht => h ⟨j, ht⟩)

/-- The cutoff t ≤ floor(log₂(k+2)) is written in exponential form.
The added bound t ≤ k+2 makes the finite Boolean search explicit. -/
def rows (j k : ℕ) : Bool :=
  decide (∃ t ∈ Finset.range (k+2+1), 2^t ≤ k+2 ∧ A.halt j t = true)

def record (n : ℕ) : Bool := A.rows (Nat.unpair n).2 (Nat.unpair n).1

def flags (j : ℕ) : Bool := if ∃ t, A.halt j t = true then true else false

theorem row_iff (j k : ℕ) :
    A.rows j k = true ↔ ∃ t, t ≤ k+2 ∧ 2^t ≤ k+2 ∧ A.halt j t = true := by
  simp only [rows, decide_eq_true_eq, Finset.mem_range, Nat.lt_succ_iff]

theorem rows_mono (j k l : ℕ) (h : k ≤ l) (hk : A.rows j k = true) :
    A.rows j l = true := by
  obtain ⟨t, ht, he, hh⟩ := (A.row_iff j k).mp hk
  exact (A.row_iff j l).mpr ⟨t, by omega, by omega, hh⟩

theorem stabilizes : Stabilizes A.rows A.flags := by
  intro j
  by_cases hx : ∃ t, A.halt j t = true
  · rw [flags, if_pos hx]
    obtain ⟨t, ht⟩ := hx
    filter_upwards [eventually_ge_atTop (t + 2^t)] with k hk
    have h₁ : t ≤ k := le_trans (Nat.le_add_right _ _) hk
    have h₂ : 2^t ≤ k := le_trans (Nat.le_add_left _ _) hk
    exact (A.row_iff j k).mpr ⟨t, h₁.trans (Nat.le_add_right _ _),
      h₂.trans (Nat.le_add_right _ _), ht⟩
  · rw [flags, if_neg hx]
    apply Eventually.of_forall
    intro k
    cases he : A.rows j k with
    | false => rfl
    | true =>
      obtain ⟨t, _, _, ht⟩ := (A.row_iff j k).mp he
      exact (hx ⟨t, ht⟩).elim

theorem flags_iff : A.allLine ↔ ∀ j, A.flags j = false := by
  unfold allLine
  simp only [A.line_iff_nonhalting, flags]
  simp

theorem line_iff_record : A.allLine ↔ ∀ n, A.record n = false := by
  constructor
  · intro hl n
    cases he : A.record n with
    | false => rfl
    | true =>
      obtain ⟨t, _, _, ht⟩ := (A.row_iff (Nat.unpair n).2 (Nat.unpair n).1).mp he
      exact (A.allLine_iff_nonhalting.mp hl ⟨_, t, ht⟩).elim
  · intro hr
    apply A.flags_iff.mpr
    intro j
    obtain ⟨k, hk⟩ := (A.stabilizes j).exists
    rw [← hk]
    simpa only [record, Nat.unpair_pair] using hr (Nat.pair k j)

theorem line_iff_reading : A.allLine ↔ reading A.record = 0 :=
  A.line_iff_record.trans (reading_eq_zero_iff A.record).symm

theorem line_iff_sample : A.allLine ↔ sample (chart (binaryCube A.record)) = 0 := by
  rw [sample_binary]
  exact A.line_iff_reading

theorem line_iff_mass : A.allLine ↔ baseMass A.flags = 0 := by
  rw [baseMass_eq_zero_iff, badFlag_eq_zero_iff]
  exact A.flags_iff

end FieldSearch
end EmporerAllDimensions.HerglotzDynamics.Cross.Next
end
