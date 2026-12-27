import Mathlib

/-! BX07 and BX08. Exact comparison of marked sets, and reduction by
unitary norm twists. All arithmetic realization data are explicit. -/

set_option autoImplicit false
noncomputable section
namespace CanonicalURH

def Line (A : Set ℂ) : Prop := ∀ z ∈ A, z.re = 1/2
def H : Set ℂ := {z | z.re = 1/2}
def reSet (A : Set ℂ) : Set ℝ := Complex.re '' A

/-- This comparison allows unrestricted Grand marks. -/
theorem line_union_diff (A B : Set ℂ) :
    Line (A ∪ B) ↔ Line A ∧ Line (B ∖ A) := by
  constructor
  · intro h
    exact ⟨fun z hz => h z (Or.inl hz), fun z hz => h z (Or.inr hz.1)⟩
  · rintro ⟨ha,hb⟩ z (hz | hz)
    · exact ha z hz
    · by_cases h : z ∈ A
      · exact ha z h
      · exact hb z ⟨hz,h⟩

theorem mismatch (A B : Set ℂ) :
    (Line A ∧ Line (B ∖ A)) ↔ (Line B ∧ Line (A ∖ B)) := by
  rw [← line_union_diff A B, ← line_union_diff B A, Set.union_comm A B]

theorem selected_remainder {B : Set ℂ} (hb : Line B) (C M : Set ℂ) :
    Line (C ∪ M) ↔ Line (C ∖ B) ∧ Line (M ∖ (B ∪ C)) := by
  constructor
  · intro h
    exact ⟨fun z hz => h z (Or.inl hz.1), fun z hz => h z (Or.inr hz.1)⟩
  · rintro ⟨hc,hm⟩ z hz
    by_cases h : z ∈ B
    · exact hb z h
    by_cases g : z ∈ C
    · exact hc z ⟨g,h⟩
    exact hm z ⟨Or.resolve_left hz g, fun e => Or.elim e h g⟩

/-- Strip membership, unitary twists, left-to-right duality, and one
genuine critical-line zero. -/
structure Twists (C : Set ℂ) : Prop where
  strip : ∀ {z : ℂ}, z ∈ C → 0 < z.re ∧ z.re < 1
  vertical : ∀ {z w : ℂ}, z ∈ C → z.re = w.re → w ∈ C
  dual : ∀ {z : ℂ}, z ∈ C → z.re < 1/2 → 1 - z ∈ C
  seed : ∃ z ∈ C, z.re = 1/2

/-- Mark covariance for L(s,π_t)=u(s)L(s+it,π). -/
theorem twists_of_rows {ι : Type*} (Z : ι → ℂ → Prop) (tw : ι → ℝ → ι) (dual : ι → ι)
    (strip : ∀ i z, Z i z → 0 < z.re ∧ z.re < 1)
    (cov : ∀ i (r : ℝ) z, Z (tw i r) z ↔ Z i (z + (r : ℂ) * Complex.I))
    (reflection : ∀ i z, Z i z → z.re < 1/2 → Z (dual i) (1-z))
    (seed : ∃ i z, Z i z ∧ z.re = 1/2) :
    Twists {z | ∃ i, Z i z} := by
  constructor
  · rintro z ⟨i,hi⟩
    exact strip i z hi
  · rintro z w ⟨i,hi⟩ he
    refine ⟨tw i (z.im - w.im), (cov i _ w).mpr ?_⟩
    have eq : w + ((z.im - w.im : ℝ) : ℂ) * Complex.I = z := by
      apply Complex.ext
      · simp [he]
      · simp <;> ring
    rw [eq]
    exact hi
  · rintro z ⟨i,hi⟩ hl
    exact ⟨dual i,reflection i z hi hl⟩
  · obtain ⟨i,z,hi,he⟩ := seed
    exact ⟨z,⟨i,hi⟩,he⟩

variable {C : Set ℂ}

theorem vertical_iff (t : Twists C) (z : ℂ) : z ∈ C ↔ z.re ∈ reSet C := by
  constructor
  · intro hz
    exact ⟨z,hz,rfl⟩
  · rintro ⟨w,hw,he⟩
    exact t.vertical hw he

theorem real_section (t : Twists C) (x : ℝ) : x ∈ reSet C ↔ (x : ℂ) ∈ C :=
  (vertical_iff t (x : ℂ)).symm

theorem critical_subset (t : Twists C) : H ⊆ C := by
  obtain ⟨z,hz,he⟩ := t.seed
  intro w hw
  change w.re = 1/2 at hw
  exact t.vertical hz (he.trans hw.symm)

theorem line_iff_real_test (t : Twists C) :
    Line C ↔ ∀ σ : ℝ, 1/2 < σ → σ < 1 → (σ : ℂ) ∉ C := by
  constructor
  · intro h σ hs _ hz
    exact hs.ne' (h (σ : ℂ) hz)
  · intro test
    have upper : ∀ z ∈ C, z.re ≤ 1/2 := by
      intro z hz
      apply le_of_not_gt
      intro hs
      exact test z.re hs (t.strip hz).2 (t.vertical hz rfl)
    intro z hz
    apply le_antisymm (upper z hz)
    apply le_of_not_gt
    intro hl
    have h := upper (1-z) (t.dual hz hl)
    rw [Complex.sub_re, Complex.one_re] at h
    linarith

theorem real_witness (t : Twists C) (h : ¬ Line C) :
    ∃ σ : ℝ, 1/2 < σ ∧ σ < 1 ∧ (σ : ℂ) ∈ C := by
  by_contra hn
  exact h ((line_iff_real_test t).mpr fun σ hs hu hz => hn ⟨σ,hs,hu,hz⟩)

theorem line_iff_critical (t : Twists C) : Line C ↔ C = H := by
  constructor
  · intro h
    refine Set.Subset.antisymm ?_ (critical_subset t)
    intro z hz
    exact h z hz
  · intro h z hz
    rw [h] at hz
    exact hz

theorem vertical_cover (t : Twists C) (M : Set ℂ) :
    M ⊆ C ↔ reSet M ⊆ reSet C := by
  constructor
  · rintro h _ ⟨z,hz,rfl⟩
    exact ⟨z,h hz,rfl⟩
  · intro h z hz
    exact (vertical_iff t z).mpr (h ⟨z,hz,rfl⟩)

theorem motive_cover (t : Twists C) (M : Set ℂ) :
    Line (M ∖ C) ↔ reSet M ⊆ reSet C := by
  rw [← vertical_cover t M]
  constructor
  · intro h z hz
    by_contra hn
    exact hn (critical_subset t (show z ∈ H from h z ⟨hz,hn⟩))
  · intro h z hz
    exact (hz.2 (h hz.1)).elim

theorem twist_criterion (t : Twists C) (M : Set ℂ) :
    Line (C ∪ M) ↔ C = H ∧ reSet M ⊆ reSet C := by
  rw [line_union_diff, line_iff_critical t, motive_cover t]

theorem selected_comparison (t : Twists C) (M B : Set ℂ) :
    (Line (C ∪ M) ∧ B ⊆ C ∪ M) ↔ (Line B ∧ C ∪ M ⊆ B ∪ H) := by
  constructor
  · rintro ⟨ha,hb⟩
    refine ⟨fun z hz => ha z (hb hz), ?_⟩
    intro z hz
    exact Or.inr (ha z hz)
  · rintro ⟨hb,ha⟩
    constructor
    · intro z hz
      exact Or.elim (ha hz) (hb z) (fun h => h)
    · intro z hz
      exact Or.inl (critical_subset t (show z ∈ H from hb z hz))

#print axioms mismatch
#print axioms selected_remainder
#print axioms twists_of_rows
#print axioms line_iff_real_test
#print axioms motive_cover
#print axioms twist_criterion
#print axioms selected_comparison

end CanonicalURH
end
