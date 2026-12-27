import LihWang.WX02.Spine.StageData
import LihWang.WX02.Spine.Small
import LihWang.WX02.Spine.Extraction
import LihWang.WX02.Spine.FiniteTail
import LihWang.WX02.Spine.Twelve
import LihWang.WX02.Spine.Moments
import LihWang.WX02.Spine.Radial
import LihWang.WX02.Spine.Support

/-!
Lih–Wang WX02. PreLean reductions for §§40–48.
The original main theorem takes Coverage. The smaller domain needed by
main_positive is explicit in PositiveCoverage. Neither is asserted.
-/

namespace LihWang.WX02

variable {m n : ℕ}

def SparseRange (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ r : ℕ, (RowSupport A r ∨ RowSupport A.transpose r) ∧ 16 * r^2 ≤ n

def ThreeActive (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  RowSupport A 3 ∨ RowSupport A.transpose 3

def SixCertificate (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  7 ≤ n ∧ ((RowSupport A 6 ∧ SixSigns A) ∨
    (RowSupport A.transpose 6 ∧ SixSigns A.transpose))

/-- The last option is for a bound obtained, for example, by stationary
point analysis. No increase of the ratio of matching polynomials is assumed. -/
def ProperTest (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (U : ℝ) : Prop :=
  PrefixBound m (excess A) (reference m) U ∨
  (DriftSign A ∧ TotalTest A U) ∨
  (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → WeightedTest A U t)

def Alternatives {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (S : Stages A) : Prop :=
  (DiffuseEstimates A ∧
    (Real.log (2 * Real.exp (cost A) - 1) ≤ S.value ∨ VarianceTarget S)) ∨
  (∃ U : ℝ, ProperTest A U ∧ Real.log (1 + max U 0) ≤ S.value)

theorem chord_of_stages {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    (hA : DS A) (S : Stages A) (h : Alternatives S) : HalfChord A := by
  rcases h with ⟨hd,hg⟩ | ⟨U,ht,hg⟩
  · rcases hg with hlog | hv
    · exact diffuse_matrix (Nat.succ_pos _) S hd (diffuse_gate_of_log hlog)
    · exact diffuse_matrix_of_variance (Nat.succ_pos _) hA S hd hv
  · rcases ht with hp | ⟨hs,hm⟩ | hw
    · exact prefix_of_log_gate hp S.lower hg
    · exact total_of_log_gate hs hm S.lower hg
    · intro t h₁ h₂
      exact weighted_to_chord h₁ h₂ (hw t h₁ h₂) (payment_of_log S.lower hg)

theorem chord_of_six {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : DS A) (h : SixCertificate A) : HalfChord A := by
  rcases h with ⟨hn,⟨hs,hc⟩ | ⟨hs,hc⟩⟩
  · exact six_rows_of_signs hn hA hs hc
  · exact transpose_half (six_rows_of_signs hn (ds_transpose hA) hs hc)

theorem chord_of_sparse {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hA : DS A) (h : SparseRange A) : HalfChord A := by
  obtain ⟨r, hs, hd⟩ := h
  intro t ht hu
  have he := lih_wang_sparse hn hA hs hd (1 - t) (by linarith) (by linarith)
  rw [show (1 : ℝ) - (1 - t) = t by ring] at he
  exact he

/-- Sufficient coverage for the current Lean reduction. It is intentionally
broader than the filtered grid in the paper. Neither the finite grid reduction
nor the paper's range exclusions are silently imported as facts. -/
def Coverage : Prop :=
  ∀ (m : ℕ) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
    4 ≤ m + 1 → DS A → ¬ ThreeActive A → ¬ SparseRange A →
      SixCertificate A ∨ ∃ S : Stages A, Alternatives S

theorem halfChord_of_coverage (cover : Coverage)
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) (hA : DS A) : HalfChord A := by
  cases n with
  | zero => omega
  | succ m =>
      by_cases h3 : ThreeActive A
      · exact three_active hn hA h3
      by_cases hsp : SparseRange A
      · exact chord_of_sparse hn hA hsp
      have h4 : 4 ≤ m + 1 := by
        by_contra h
        apply h3
        left
        refine ⟨Finset.univ, ?_, fun i hi => (hi (Finset.mem_univ i)).elim⟩
        rw [Finset.card_univ, Fintype.card_fin]
        omega
      rcases cover m A h4 hA h3 hsp with h6 | ⟨S, h⟩
      · exact chord_of_six hA h6
      · exact chord_of_stages hA S h

/-- Return to the project's original alpha parameter and unnormalized permanent. -/
theorem public_of_halfChord {A : Matrix (Fin n) (Fin n) ℝ} (h : HalfChord A)
    (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent := by
  have he := h (1 - α) (by linarith) (by linarith)
  unfold line d at he
  rwa [show (1 : ℝ) - (1 - α) = α by ring] at he

/-- Independent target with no new analytic inputs. -/
theorem lih_wang_three {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hA : DS A) (h3 : ThreeActive A)
    (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  public_of_halfChord (three_active hn hA h3) α hl hu

/-- Conditional endpoint. The remaining coverage proof is not supplied. -/
theorem main (cover : Coverage) (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 1 ≤ n) (hA : DS A) (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  public_of_halfChord (halfChord_of_coverage cover A hn hA) α hl hu

/-- Direct polynomial cases, either orientation. -/
def ShortTail (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  FiniteTail A ∨ FiniteTail A.transpose

def TwelveRange (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ r : ℕ, (RowSupport A r ∨ RowSupport A.transpose r) ∧ 12*r^2 ≤ n

theorem certificate_of_short {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : DS A) (hf : ShortTail A) : SixCertificate A := by
  rcases hf with h | h
  · obtain ⟨hn,hs,hc⟩ := finiteTail_signs hA h
    exact ⟨hn, Or.inl ⟨hs,hc⟩⟩
  · obtain ⟨hn,hs,hc⟩ := finiteTail_signs (ds_transpose hA) h
    exact ⟨hn, Or.inr ⟨hs,hc⟩⟩

theorem lih_wang_short {A : Matrix (Fin n) (Fin n) ℝ} (hA : DS A) (hf : ShortTail A)
    (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  public_of_halfChord (chord_of_six hA (certificate_of_short hA hf)) α hl hu

theorem lih_wang_twelve {r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 1 ≤ n) (hA : DS A) (hs : RowSupport A r ∨ RowSupport A.transpose r)
    (hd : 12*r^2 ≤ n) (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  public_of_halfChord (twelve_active hn hA hs hd) α hl hu

theorem chord_of_extraction {A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    (hA : DS A) (hp : Positive A) (E : Extraction A)
    (h : Alternatives (E.stages (Nat.succ_pos m) hp)) : HalfChord A :=
  chord_of_stages hA _ h

/-- A sufficient way to supply the comparison from the concrete stage
polynomials. The payment must hold for the chosen extraction. Here it
is required uniformly so no selection principle for roots is needed. -/
theorem chord_of_interior_split {A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ}
    (hA : DS A) (hp : Positive A)
    (hs : ∀ (j : Fin (m+1)) (y : Fin (m+1) → ℝ), 0 < j.val → j.val + 1 < m+1 →
      (∀ i, 0 < y i) → RealStageSplit (j.val + 1) (stageCoeff A j y))
    (h : ∀ E : Extraction A, Alternatives (E.stages (Nat.succ_pos m) hp)) :
    HalfChord A := by
  obtain ⟨E⟩ := extraction_of_interior_split hp hs
  exact chord_of_extraction hA hp E (h E)

/-- Only strictly positive matrices outside the three direct cases. -/
def PositiveCoverage : Prop :=
  ∀ (m : ℕ) (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ),
    4 ≤ m+1 → DS A → Positive A → ¬ ThreeActive A → ¬ TwelveRange A →
      ¬ ShortTail A → SmallSigns A ∨ SixCertificate A ∨ ∃ S : Stages A, Alternatives S

theorem positive_of_coverage (cover : Coverage) : PositiveCoverage := by
  intro m A hn hA _ h3 h12 _
  right
  apply cover m A hn hA h3
  rintro ⟨r, hs, hd⟩
  exact h12 ⟨r, hs, by omega⟩

theorem halfChord_of_positiveCoverage (cover : PositiveCoverage)
    (A : Matrix (Fin n) (Fin n) ℝ) (hn : 1 ≤ n) (hA : DS A) : HalfChord A := by
  refine halfChord_of_positive hn hA ?_
  intro B hB hp
  cases n with
  | zero => omega
  | succ m =>
    by_cases h3 : ThreeActive B
    · exact three_active hn hB h3
    by_cases h12 : TwelveRange B
    · obtain ⟨r, hs, hd⟩ := h12
      exact twelve_active hn hB hs hd
    by_cases hf : ShortTail B
    · exact chord_of_six hB (certificate_of_short hB hf)
    have h4 : 4 ≤ m+1 := by
      by_contra h
      apply h3
      left
      obtain ⟨I,hI,ho⟩ := support_order B
      exact ⟨I, by omega, ho⟩
    rcases cover m B h4 hB hp h3 h12 hf with hs | h | ⟨S, h⟩
    · exact chord_of_small hB hs
    · exact chord_of_six hB h
    · exact chord_of_stages hB S h

theorem main_positive (cover : PositiveCoverage) (A : Matrix (Fin n) (Fin n) ℝ)
    (hn : 1 ≤ n) (hA : DS A) (α : ℝ) (hl : 1 / 2 ≤ α) (hu : α ≤ 1) :
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * (J n).permanent + (1 - α) * A.permanent :=
  public_of_halfChord (halfChord_of_positiveCoverage cover A hn hA) α hl hu

end LihWang.WX02
