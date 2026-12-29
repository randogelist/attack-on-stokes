import SCBConservation.Link.Spine.ClosedDrift
import SCBConservation.core

/-!
For each finite row a single smooth datum must pass every active pair
of indices in that row. The datum may vary with the row. The onset at a
given level and the positive lower bound stay fixed across rows.
-/
set_option autoImplicit false
noncomputable section
namespace SCBConservation.Link
open Set MethbokeAddon.EhrenfestObstruction

structure Family (X : Type) where
  ν : ℝ
  hν : 0 < ν
  datum : X → SmoothDatum
  r : ℝ
  hr : 0 < r
  δ : ℝ
  hδ : 0 < δ
  onset : ℕ → ℕ

namespace Family
variable {X : Type} (A : Family X)

/-- The cutoff index n means a cutoff of n+1 in the project's convention. -/
def window (k : ℕ) : Set X :=
  ⋂ m : ℕ, ⋂ _ : m ≤ k, ⋂ n : ℕ, ⋂ _ : A.onset m ≤ n, ⋂ _ : n ≤ k,
    {x : X | A.δ ≤ SCBGoal02.floorAt A.ν A.hν (A.datum x) A.r m n}

theorem mem_window (x : X) (k : ℕ) :
    x ∈ A.window k ↔ ∀ m : ℕ, m ≤ k → ∀ n : ℕ, A.onset m ≤ n → n ≤ k →
      A.δ ≤ SCBGoal02.floorAt A.ν A.hν (A.datum x) A.r m n := by
  simp only [window, mem_iInter, mem_setOf_eq]

theorem smaller {j k : ℕ} (h : j ≤ k) : A.window k ⊆ A.window j := by
  intro x hx
  exact (A.mem_window x j).mpr fun m hm n hn hnj =>
    (A.mem_window x k).mp hx m (hm.trans h) n hn (hnj.trans h)

variable [TopologicalSpace X]

/-- Continuity is required separately for each fixed Galerkin cutoff. -/
structure Regular : Prop where
  enstrophy : ∀ n : ℕ, Continuous
    (fun p : X × ℝ => canonicalEnstrophy A.ν A.hν (A.datum p.1) n (max 0 p.2))
  drift : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → Continuous
    (fun x : X => canonicalDrift A.ν A.hν (A.datum x) A.r n t)

theorem closed_of_regular (reg : A.Regular) (k : ℕ) : IsClosed (A.window k) := by
  unfold window
  refine isClosed_iInter fun m => isClosed_iInter fun _ =>
    isClosed_iInter fun n => isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact closed_floor A.ν A.hν A.datum A.r A.δ m n (reg.enstrophy n) (reg.drift n)

/-- Equivalence for the specified slope and onsets, preserving the datum. -/
theorem finite_iff [CompactSpace X] (hc : ∀ k : ℕ, IsClosed (A.window k)) :
    (∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ (A.window k).Nonempty) ↔
      ∃ x : X, ∀ m n : ℕ, A.onset m ≤ n →
        A.δ ≤ SCBGoal02.floorAt A.ν A.hν (A.datum x) A.r m n := by
  constructor
  · intro rows
    have ne (j : ℕ) : (A.window j).Nonempty := by
      obtain ⟨k, hj, x, hx⟩ := rows j
      exact ⟨x, A.smaller hj hx⟩
    obtain ⟨x, hx⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        A.window (fun i => A.smaller (Nat.le_succ i)) ne
        (hc 0).isCompact hc
    refine ⟨x, ?_⟩
    intro m n hn
    exact (A.mem_window x (max m n)).mp (mem_iInter.mp hx (max m n))
      m (le_max_left m n) n hn (le_max_right m n)
  · rintro ⟨x, hx⟩ j
    exact ⟨j, le_rfl, x, (A.mem_window x j).mpr fun m _ n hn _ => hx m n hn⟩

theorem scb [CompactSpace X] (hc : ∀ k : ℕ, IsClosed (A.window k))
    (rows : ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ (A.window k).Nonempty) :
    SCBGoal01.SCB := by
  obtain ⟨x, hx⟩ := (A.finite_iff hc).mp rows
  exact SCBGoal02.scb_iff_persistent.mpr
    ⟨A.ν, A.hν, A.datum x, A.r, A.hr, A.δ, A.hδ, fun m => ⟨A.onset m, hx m⟩⟩

end Family

/-- Exact analytical characterization. The forward direction puts a
native witness in a constant family. It gives no effective encoding or
fixed arithmetic checker for the arbitrary smooth datum. -/
theorem native_iff (X : Type) [TopologicalSpace X] [CompactSpace X] [Nonempty X] :
    SCBGoal01.SCB ↔ ∃ A : Family X, (∀ k : ℕ, IsClosed (A.window k)) ∧
      ∀ j : ℕ, ∃ k : ℕ, j ≤ k ∧ (A.window k).Nonempty := by
  constructor
  · intro hs
    obtain ⟨ν, hν, a, r, hr, δ, hδ, hp⟩ := SCBGoal02.scb_iff_persistent.mp hs
    let N (m : ℕ) := Classical.choose (hp m)
    let A : Family X := ⟨ν, hν, fun _ => a, r, hr, δ, hδ, N⟩
    have hall (x : X) (k : ℕ) : x ∈ A.window k := by
      exact (A.mem_window x k).mpr fun m _ n hn _ => Classical.choose_spec (hp m) n hn
    refine ⟨A, ?_, ?_⟩
    · intro k
      have he : A.window k = Set.univ := Set.eq_univ_of_forall (fun x => hall x k)
      rw [he]
      exact isClosed_univ
    · intro j
      obtain ⟨x⟩ := (inferInstance : Nonempty X)
      exact ⟨j, le_rfl, x, hall x j⟩
  · rintro ⟨A, hc, hw⟩
    exact A.scb hc hw


/-- Fix the family, slope and schedule for every b independently of the
proof and the accepted rows. The compact parameter space may vary with b. -/
structure Scheme where
  X : ℕ → Type
  top : ∀ b : ℕ, TopologicalSpace (X b)
  compact : ∀ b : ℕ, @CompactSpace (X b) (top b)
  family : ∀ b : ℕ, Family (X b)
  closed : ∀ b : ℕ,
    letI : TopologicalSpace (X b) := top b
    ∀ k : ℕ, IsClosed ((family b).window k)

/-- Only cofinally many rows need the forward certificate implication. -/
def CompactSound (D : Test) (C : Scheme) : Prop :=
  ∀ b j : ℕ, ∃ k : ℕ, j ≤ k ∧
    ∀ c : ℕ, Standard.verifies D b k c → ((C.family b).window k).Nonempty

/-- Exact interpretation for the specific chosen sequence of families.
Coverage of every possible native witness is a separate question. -/
def Represented (C : Scheme) : Prop :=
  ∃ (b : ℕ) (x : C.X b), ∀ m n : ℕ, (C.family b).onset m ≤ n →
    (C.family b).δ ≤ SCBGoal02.floorAt (C.family b).ν (C.family b).hν
      ((C.family b).datum x) (C.family b).r m n

def ExactWindows (D : Test) (C : Scheme) : Prop :=
  ∀ b k : ℕ, (∃ c : ℕ, Standard.verifies D b k c) ↔ ((C.family b).window k).Nonempty

theorem represented_of_uniform {D : Test} {C : Scheme} (sound : CompactSound D C)
    (h : Standard.Uniform D) : Represented C := by
  obtain ⟨b, hb⟩ := h
  letI : TopologicalSpace (C.X b) := C.top b
  letI : CompactSpace (C.X b) := C.compact b
  refine ⟨b, ((C.family b).finite_iff (C.closed b)).mp ?_⟩
  intro j
  obtain ⟨k, hj, hk⟩ := sound b j
  obtain ⟨c, hcheck⟩ := hb k
  exact ⟨k, hj, hk c hcheck⟩

theorem represented_iff {D : Test} {C : Scheme} (e : ExactWindows D C) :
    Holds Standard.hf D.body ↔ Represented C := by
  rw [Standard.budget_iff]
  constructor
  · have s : CompactSound D C :=
      fun b j => ⟨j, le_rfl, fun c hc => (e b j).mp ⟨c, hc⟩⟩
    exact represented_of_uniform s
  · rintro ⟨b, x, hx⟩
    refine ⟨b, ?_⟩
    intro k
    exact (e b k).mpr ⟨x, ((C.family b).mem_window x k).mpr fun m _ n hn _ => hx m n hn⟩

theorem scb_of_represented {C : Scheme} (h : Represented C) : SCBGoal01.SCB := by
  obtain ⟨b, x, hx⟩ := h
  let A := C.family b
  exact SCBGoal02.scb_iff_persistent.mpr
    ⟨A.ν, A.hν, A.datum x, A.r, A.hr, A.δ, A.hδ, fun m => ⟨A.onset m, hx m⟩⟩

theorem scb_of_windows {D : Test} {C : Scheme} (sound : CompactSound D C)
    (h : Standard.Uniform D) : SCBGoal01.SCB :=
  scb_of_represented (represented_of_uniform sound h)

end SCBConservation.Link
end
