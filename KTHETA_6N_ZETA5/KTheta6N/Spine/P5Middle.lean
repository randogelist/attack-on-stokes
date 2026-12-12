import KTheta6N.Spine.P3Middle

/-!
Finite greedy allocation for the middle-prime slot construction.

These are uncompiled proof candidates. They construct the actual greedy
minimum and the prefix multiplicities; they do not establish the ZMod root
counts, construct the root multisets, or prove the frozen deficit comparison.
In particular, `CustomChain.MiddleCoefficients` remains unproved here.
-/

open Finset
open scoped BigOperators

noncomputable section
namespace KTheta.Phase5Middle

/-- Every integer-valued function on a nonempty finite set attains its
minimum. The use of classical choice is explicit and introduces no axiom
beyond Lean's ordinary classical reasoning. -/
theorem exists_finite_min (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℤ) :
    ∃ c ∈ s, ∀ d ∈ s, f c ≤ f d := by
  have himage : (s.image f).Nonempty := by
    obtain ⟨c, hc⟩ := hs
    exact ⟨f c, Finset.mem_image.mpr ⟨c, hc, rfl⟩⟩
  have hmin := Finset.min'_mem (s.image f) himage
  obtain ⟨c, hc, hval⟩ := Finset.mem_image.mp hmin
  refine ⟨c, hc, ?_⟩
  intro d hd
  rw [hval]
  exact Finset.min'_le (s.image f) (f d) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)

/-- A chosen minimizer; ties may be settled arbitrarily, since none of the
following inequalities depends on the tie-breaking choice. -/
def minClass (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℤ) : ℕ :=
  Classical.choose (exists_finite_min s hs f)

theorem minClass_mem (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℤ) :
    minClass s hs f ∈ s :=
  (Classical.choose_spec (exists_finite_min s hs f)).1

theorem minClass_le (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → ℤ)
    (c : ℕ) (hc : c ∈ s) : f (minClass s hs f) ≤ f c :=
  (Classical.choose_spec (exists_finite_min s hs f)).2 c hc

/-- The next slot for class c at its current multiplicity. -/
def slotValue (alpha e : ℕ → ℤ) (m : ℕ → ℕ) (c : ℕ) : ℤ :=
  e c * (alpha c + 2 * (m c : ℤ))

/-- Prefix multiplicities after j greedy choices. Each successor increments
exactly one class from the supplied finite set. -/
def greedyCounts (s : Finset ℕ) (hs : s.Nonempty)
    (alpha e : ℕ → ℤ) : ℕ → ℕ → ℕ
  | 0 => fun _ => 0
  | j + 1 =>
    let m := greedyCounts s hs alpha e j
    let c := minClass s hs (slotValue alpha e m)
    fun d => if d = c then m d + 1 else m d

/-- The class and value chosen at step j. -/
def greedyClass (s : Finset ℕ) (hs : s.Nonempty)
    (alpha e : ℕ → ℤ) (j : ℕ) : ℕ :=
  minClass s hs (slotValue alpha e (greedyCounts s hs alpha e j))

def greedyValue (s : Finset ℕ) (hs : s.Nonempty)
    (alpha e : ℕ → ℤ) (j : ℕ) : ℤ :=
  slotValue alpha e (greedyCounts s hs alpha e j)
    (greedyClass s hs alpha e j)

theorem greedyClass_mem (s : Finset ℕ) (hs : s.Nonempty)
    (alpha e : ℕ → ℤ) (j : ℕ) : greedyClass s hs alpha e j ∈ s :=
  minClass_mem s hs _

/-- The defining slot inequality (A) in the middle-prime derivation. -/
theorem greedyValue_le_slot (s : Finset ℕ) (hs : s.Nonempty)
    (alpha e : ℕ → ℤ) (j c : ℕ) (hc : c ∈ s) :
    greedyValue s hs alpha e j ≤
      e c * (alpha c + 2 * (greedyCounts s hs alpha e j c : ℤ)) := by
  exact minClass_le s hs _ c hc

theorem greedyCounts_succ (s : Finset ℕ) (hs : s.Nonempty)
    (alpha e : ℕ → ℤ) (j c : ℕ) :
    greedyCounts s hs alpha e (j+1) c =
      greedyCounts s hs alpha e j c +
        (if c = greedyClass s hs alpha e j then 1 else 0) := by
  simp only [greedyCounts, greedyClass]
  split_ifs <;> simp_all

/-- The multiplicities assigned to the rows sum to the row index. This
constructively supplies the degree budget used by `Phase2Middle.row_basis`. -/
theorem greedyCounts_sum (s : Finset ℕ) (hs : s.Nonempty)
    (alpha e : ℕ → ℤ) (j : ℕ) :
    ∑ c ∈ s, greedyCounts s hs alpha e j c = j := by
  induction j with
  | zero => simp [greedyCounts]
  | succ j ih =>
      simp_rw [greedyCounts_succ]
      rw [Finset.sum_add_distrib, ih]
      have hc := greedyClass_mem s hs alpha e j
      simp [hc]

/-- Every class progression is nondecreasing in its multiplicity when the
class scale is nonnegative. -/
theorem slotValue_mono (alpha e : ℕ → ℤ) (m m' : ℕ → ℕ) (c : ℕ)
    (he : 0 ≤ e c) (hm : m c ≤ m' c) :
    slotValue alpha e m c ≤ slotValue alpha e m' c := by
  have hmZ : (m c : ℤ) ≤ (m' c : ℤ) := by exact_mod_cast hm
  have hprod := mul_nonneg he (sub_nonneg.mpr hmZ)
  unfold slotValue
  nlinarith

/-- The greedily selected slot values are nondecreasing. This is the
ordering needed to compare the selected rows to the finite deficit profile. -/
theorem greedyValue_mono_step (s : Finset ℕ) (hs : s.Nonempty)
    (alpha e : ℕ → ℤ) (he : ∀ c ∈ s, 0 ≤ e c) (j : ℕ) :
    greedyValue s hs alpha e j ≤ greedyValue s hs alpha e (j+1) := by
  let c := greedyClass s hs alpha e (j+1)
  have hc : c ∈ s := greedyClass_mem s hs alpha e (j+1)
  have hm : greedyCounts s hs alpha e j c ≤
      greedyCounts s hs alpha e (j+1) c := by
    rw [greedyCounts_succ]
    omega
  calc
    greedyValue s hs alpha e j ≤
        slotValue alpha e (greedyCounts s hs alpha e j) c :=
      greedyValue_le_slot s hs alpha e j c hc
    _ ≤ slotValue alpha e (greedyCounts s hs alpha e (j+1)) c :=
      slotValue_mono alpha e _ _ c (he c hc) hm
    _ = greedyValue s hs alpha e (j+1) := rfl

/-- The greedy row construction satisfies the degree budget for every
finite family of row indices. -/
theorem greedy_row_basis (n : ℕ) (s : Finset ℕ) (hs : s.Nonempty)
    (alpha e : ℕ → ℤ) :
    (∀ j : Fin (6*n),
      (Phase2Middle.row s (greedyCounts s hs alpha e j.val) j.val).natDegree < 6*n) ∧
    (NormMiddle.coeffMatrix (fun j : Fin (6*n) =>
      Phase2Middle.row s (greedyCounts s hs alpha e j.val) j.val)).det = 1 := by
  apply Phase2Middle.row_basis
  intro j
  exact (greedyCounts_sum s hs alpha e j.val).le

/-- In the frozen middle problem the representative class set is nonempty,
even before any prime or size assumptions are imposed. -/
theorem middle_classes_nonempty (p : ℕ) :
    (Finset.range (p/2+1)).Nonempty := by
  exact ⟨0, Finset.mem_range.mpr (by omega)⟩

/-- The allocation specialized to the actual frozen square classes and
their integer offsets and scales. -/
def frozenCounts (n p : ℕ) : ℕ → ℕ → ℕ :=
  greedyCounts (Finset.range (p/2+1)) (middle_classes_nonempty p)
    (Normalization.Profile.alpha n p) Normalization.Profile.classScale

def frozenValue (n p j : ℕ) : ℤ :=
  greedyValue (Finset.range (p/2+1)) (middle_classes_nonempty p)
    (Normalization.Profile.alpha n p) Normalization.Profile.classScale j

theorem frozenCounts_sum (n p j : ℕ) :
    ∑ c ∈ Finset.range (p/2+1), frozenCounts n p j c = j :=
  greedyCounts_sum _ _ _ _ _

theorem frozenValue_le_slot (n p j c : ℕ) (hc : c ∈ Finset.range (p/2+1)) :
    frozenValue n p j ≤ Normalization.Profile.classScale c *
      (Normalization.Profile.alpha n p c + 2 * (frozenCounts n p j c : ℤ)) :=
  greedyValue_le_slot _ _ _ _ j c hc

theorem frozenValue_mono_step (n p j : ℕ) :
    frozenValue n p j ≤ frozenValue n p (j+1) := by
  apply greedyValue_mono_step
  intro c hc
  unfold Normalization.Profile.classScale
  split_ifs <;> omega

/-- The actual frozen greedy rows form a monic determinant-one basis.
Root-count and deficit inequalities are separate obligations. -/
theorem frozen_row_basis (n p : ℕ) :
    (∀ j : Fin (6*n),
      (Phase2Middle.row (Finset.range (p/2+1)) (frozenCounts n p j.val) j.val).natDegree < 6*n) ∧
    (NormMiddle.coeffMatrix (fun j : Fin (6*n) =>
      Phase2Middle.row (Finset.range (p/2+1)) (frozenCounts n p j.val) j.val)).det = 1 :=
  greedy_row_basis n _ _ _ _

end KTheta.Phase5Middle
end
