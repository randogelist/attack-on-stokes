import EmporerAllDimensions.HerglotzDynamics.Cross.Spine.BX34
import Mathlib.Data.Finset.Max

/-! BX39. Running maxima for capped disk tests. The two analytic inputs
are the implication from a single successful test and the existence of
a successful stage for a realized positive threshold. No limit is assumed. -/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next
open Filter Topology
open scoped Classical

private def levels (m : ℕ) (P : ℕ → Prop) : Finset ℕ :=
  (Finset.range (m+1)).filter (fun l => l = 0 ∨ P l)

private theorem levels_nonempty (m : ℕ) (P : ℕ → Prop) : (levels m P).Nonempty :=
  ⟨0, by simp [levels]⟩

private def highest (m : ℕ) (P : ℕ → Prop) : ℕ :=
  (levels m P).max' (levels_nonempty m P)

private theorem highest_spec (m : ℕ) (P : ℕ → Prop) :
    highest m P ≤ m ∧ (highest m P = 0 ∨ P (highest m P)) := by
  have h : highest m P ∈ levels m P :=
    Finset.max'_mem _ (levels_nonempty m P)
  simpa only [levels, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff] using h

private theorem le_highest {m l : ℕ} {P : ℕ → Prop} (hl : l ≤ m) (hp : P l) :
    l ≤ highest m P := by
  have h : l ∈ levels m P :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hl), Or.inr hp⟩
  exact Finset.le_max' _ _ h

private theorem highest_mono {m : ℕ} {P Q : ℕ → Prop}
    (h : ∀ l, 0 < l → l ≤ m → P l → Q l) : highest m P ≤ highest m Q := by
  obtain ⟨hl, hp⟩ := highest_spec m P
  by_cases hz : highest m P = 0
  · rw [hz]; exact Nat.zero_le _
  · exact le_highest hl (h _ (Nat.pos_of_ne_zero hz) hl (hp.resolve_left hz))

/-- The row index fixes sector, disk, normalization radius and cap.
`realized i l` means some member has at least l interior zeros.
`test i l n` can include the existential over functions and all
subradii available at stage n of (88). No decidability is required. -/
structure DiskCertificates where
  marked : ℂ → Prop
  stripZero : ℂ → Prop
  cap : ℕ → ℕ
  cap_pos : ∀ i, 0 < cap i
  realized : ℕ → ℕ → Prop
  test : ℕ → ℕ → ℕ → Prop
  test_sound : ∀ i l, 0 < l → l ≤ cap i → ∀ n, test i l n → realized i l
  test_complete : ∀ i l, 0 < l → l ≤ cap i → realized i l → ∃ n, test i l n
  contains : ∀ i l, 0 < l → realized i l → ∃ z, stripZero z ∧ z.re ≠ 1/2
  disks : ∀ z, stripZero z → z.re ≠ 1/2 → ∃ i, realized i 1

namespace DiskCertificates
variable (C : DiskCertificates)

def count (i : ℕ) : ℕ := highest (C.cap i) (C.realized i)

def running (i N : ℕ) : ℕ :=
  highest (C.cap i) (fun l => ∃ n, n ≤ N ∧ C.test i l n)

theorem running_mono (i : ℕ) : Monotone (C.running i) := by
  intro N M h
  apply highest_mono
  rintro l _ _ ⟨n, hn, ht⟩
  exact ⟨n, hn.trans h, ht⟩

theorem running_le (i N : ℕ) : C.running i N ≤ C.count i := by
  apply highest_mono
  rintro l hp hl ⟨n, _, ht⟩
  exact C.test_sound i l hp hl n ht

theorem running_eventually (i : ℕ) : ∀ᶠ N in atTop, C.running i N = C.count i := by
  obtain ⟨hb, hr⟩ : C.count i ≤ C.cap i ∧ (C.count i = 0 ∨ C.realized i (C.count i)) :=
    highest_spec (C.cap i) (C.realized i)
  by_cases hz : C.count i = 0
  · exact Filter.Eventually.of_forall fun N =>
      le_antisymm (C.running_le i N) (by rw [hz]; exact Nat.zero_le _)
  obtain ⟨n, ht⟩ := C.test_complete i _ (Nat.pos_of_ne_zero hz) hb (hr.resolve_left hz)
  filter_upwards [eventually_ge_atTop n] with N hN
  exact le_antisymm (C.running_le i N)
    (le_highest (P := fun l => ∃ k, k ≤ N ∧ C.test i l k) hb ⟨n, hN, ht⟩)

theorem count_limit (i : ℕ) :
    Tendsto (fun N => (C.running i N : ℝ)) atTop (𝓝 (C.count i : ℝ)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [C.running_eventually i] with N h
  rw [h]

theorem sound (i : ℕ) (hp : 0 < C.count i) :
    ∃ z, C.stripZero z ∧ z.re ≠ 1/2 := by
  have h : C.count i = 0 ∨ C.realized i (C.count i) :=
    (highest_spec (C.cap i) (C.realized i)).2
  exact C.contains i _ hp (h.resolve_left hp.ne')

theorem cover (z : ℂ) (hs : C.stripZero z) (hz : z.re ≠ 1/2) :
    ∃ i, 0 < C.count i := by
  obtain ⟨i, hi⟩ := C.disks z hs hz
  have hp : 1 ≤ C.cap i := C.cap_pos i
  exact ⟨i, le_highest (P := C.realized i) hp hi⟩

def location : LocationData where
  marked := C.marked
  stripZero := C.stripZero
  count := C.count
  traceValue := fun i N => (C.running i N : ℝ)
  count_limit := C.count_limit
  sound := C.sound
  cover := C.cover

/-- Permanence for both the Grand slope and the analytic rows in (89). -/
theorem rows_mono : ∀ j N M, N ≤ M →
    C.location.rows j N = true → C.location.rows j M = true := by
  intro j N M hNM h
  cases j with
  | zero =>
    rw [LocationData.rows] at h ⊢
    split at h
    · rename_i hs
      obtain ⟨z, hz, hl⟩ := hs
      apply if_pos
      exact ⟨z, hz, hl.trans_le (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hNM) (abs_nonneg _))⟩
    · contradiction
  | succ j =>
    rw [LocationData.rows] at h ⊢
    have hu : C.location.traceValue (Nat.unpair j).1 N ≤
        C.location.traceValue (Nat.unpair j).1 M :=
      Nat.cast_le.mpr (C.running_mono _ hNM)
    split at h
    · rename_i hs
      exact if_pos (hs.trans_le hu)
    · contradiction

end DiskCertificates
end EmporerAllDimensions.HerglotzDynamics.Cross.Next
end
