import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX43
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose

/-! BX44. The pointwise approximation at a single observation is an input.
Uniform approximation on finite sets and the two orders of optimization
are proved below. The tail maximum has exactly the shape supplied by BX42. -/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next

open Filter Topology
open scoped Classical

structure ObservationWindow (m : ℕ) where
  times : Finset ℕ
  inhabited : times.Nonempty
  late : ∀ l ∈ times, m ≤ l

def windowCost {m : ℕ} (I : ObservationWindow m) (u : ℕ → ℝ) : ℝ :=
  (I.times.image u).max' (I.inhabited.image u)

def windowInf (A : RankClasses) (D : (ℕ → Bool) → ℕ → ℝ)
    {m : ℕ} (I : ObservationWindow m) : ℝ :=
  sInf ((fun g => windowCost I (D g)) '' A.P)

def finiteObservationValue (A : RankClasses) (D : (ℕ → Bool) → ℕ → ℝ)
    (m : ℕ) : ℝ :=
  sSup (Set.range (fun I : ObservationWindow m => windowInf A D I))

def tailObservationValue (A : RankClasses) (D : (ℕ → Bool) → ℕ → ℝ)
    (m : ℕ) : ℝ :=
  sInf ((fun g => sSup (D g '' Set.Ici m)) '' A.P)

/-- Only compare D with the target itself, single-time table limits,
and the actual tail peak. There is no uniform-in-time table premise. -/
structure ObservationData (ε f : ℕ → Bool) (D : (ℕ → Bool) → ℕ → ℝ)
    (m : ℕ) : Prop where
  lower : ∀ g l, D f l ≤ D g l
  approx : ∀ l, Tendsto (fun T => D (rankTable f T) l) atTop (𝓝 (D f l))
  peak : ∀ g, IsGreatest ((fun l => D g l) '' Set.Ici m) (uniformCost ε f g)

variable {ε f R : ℕ → Bool} {D : (ℕ → Bool) → ℕ → ℝ} {m : ℕ}

private theorem window_lower (I : ObservationWindow m) (u : ℕ → ℝ)
    {l : ℕ} (hl : l ∈ I.times) : u l ≤ windowCost I u :=
  Finset.le_max' (I.times.image u) (u l) (Finset.mem_image.mpr ⟨l, hl, rfl⟩)

private theorem window_upper (I : ObservationWindow m) (u : ℕ → ℝ)
    {c : ℝ} (h : ∀ l ∈ I.times, u l ≤ c) : windowCost I u ≤ c := by
  have hm : windowCost I u ∈ I.times.image u :=
    Finset.max'_mem _ (I.inhabited.image u)
  obtain ⟨l, hl, he⟩ := Finset.mem_image.mp hm
  exact he.ge.trans (h l hl)

/-- A single table simultaneously approaches every time in the window. -/
theorem window_approx (H : ObservationData ε f D m) (I : ObservationWindow m)
    {c : ℕ → ℝ} (hc : ∀ l, D f l < c l) :
    ∃ T, ∀ l ∈ I.times, D (rankTable f T) l ≤ c l := by
  have he : ∀ l, ∃ t, ∀ T ≥ t, D (rankTable f T) l < c l :=
    fun l => eventually_atTop.1 ((tendsto_order.1 (H.approx l)).2 _ (hc l))
  choose t ht using he
  refine ⟨(I.times.image t).max' (I.inhabited.image t), fun l hl => ?_⟩
  exact (ht l _ (Finset.le_max' (I.times.image t) (t l)
    (Finset.mem_image.mpr ⟨l, hl, rfl⟩))).le

theorem finite_window_inf (A : RankClasses) (H : ObservationData ε f D m)
    (I : ObservationWindow m) : windowInf A D I = windowCost I (D f) := by
  have hb : windowCost I (D f) ∈ lowerBounds
      ((fun g => windowCost I (D g)) '' A.P) := by
    rintro y ⟨g, _, rfl⟩
    exact window_upper I _ fun l hl => (H.lower g l).trans (window_lower I _ hl)
  refine le_antisymm ?_ (le_csInf (A.pNonempty.image (fun g => windowCost I (D g))) hb)
  by_contra! h
  let η := (windowInf A D I - windowCost I (D f)) / 2
  have hη : 0 < η := half_pos (sub_pos.mpr h)
  obtain ⟨T, ht⟩ := window_approx H I (c := fun l => D f l + η)
    (fun l => lt_add_of_pos_right _ hη)
  have he : windowInf A D I ≤ windowCost I (D (rankTable f T)) :=
    csInf_le ⟨_, hb⟩ ⟨_, A.tables f T, rfl⟩
  have hu : windowCost I (D (rankTable f T)) ≤ windowCost I (D f) + η :=
    window_upper I _ fun l hl => (ht l hl).trans (add_le_add (window_lower I (D f) hl) le_rfl)
  dsimp [η] at hu
  linarith only [h, he, hu]

/-- A singleton window containing a peak of the baseline realizes the
outer supremum even if its inner infimum fails to be attained. -/
theorem finite_observation_eq (A : RankClasses) (H : ObservationData ε f D m) :
    finiteObservationValue A D m = badFlag ε := by
  have hpeak := H.peak f
  rw [uniform_diagonal] at hpeak
  obtain ⟨l, hl, he⟩ := hpeak.1
  let I : ObservationWindow m :=
    ⟨{l}, Finset.singleton_nonempty _, by
      intro i hi
      have h : i = l := Finset.mem_singleton.mp hi
      exact h.symm ▸ (show m ≤ l from hl)⟩
  have hu : ∀ J : ObservationWindow m, windowInf A D J ≤ badFlag ε := by
    intro J
    rw [finite_window_inf A H J]
    exact window_upper J _ fun i hi => hpeak.2 ⟨i, J.late i hi, rfl⟩
  have hg : IsGreatest (Set.range (fun J : ObservationWindow m => windowInf A D J))
      (badFlag ε) := by
    refine ⟨⟨I, le_antisymm (hu I) ?_⟩, ?_⟩
    · change badFlag ε ≤ windowInf A D I
      rw [finite_window_inf A H I]
      exact he.ge.trans (window_lower I _ (Finset.mem_singleton_self l))
    · rintro y ⟨J, rfl⟩
      exact hu J
  exact hg.csSup_eq

theorem tail_observation_eq (A : RankClasses) (H : ObservationData ε f D m) :
    tailObservationValue A D m = rankInf A (uniformCost ε) f := by
  have he : (fun g => sSup (D g '' Set.Ici m)) = uniformCost ε f :=
    funext fun g => (H.peak g).csSup_eq
  rw [tailObservationValue, he, rankInf]

/-- (101). The class and analytic hypotheses remain independent. -/
theorem observation_gap {A : RankClasses} (V : VerifierData A R)
    (H : ObservationData ε (verifierOutput R) D m) :
    tailObservationValue A D m - finiteObservationValue A D m =
      if A.P = A.N then 0 else 2 := by
  rw [finite_observation_eq A H, tail_observation_eq A H, verifier_uniform_profile V,
    uniformProfile_eq, add_sub_cancel_left]

/-- This threshold uses one candidate across the entire tail. -/
theorem one_machine_iff {A : RankClasses} (V : VerifierData A R)
    (H : ObservationData ε (verifierOutput R) D m) :
    (∃ g ∈ A.P, ∀ l ≥ m, D g l ≤ 1) ↔ A.P = A.N := by
  constructor
  · rintro ⟨g, hg, hu⟩
    by_contra he
    have hn : delayedOR R ∉ A.P :=
      fun h => he (Set.Subset.antisymm A.subset (V.complete (V.successor _ h)))
    have hc : uniformCost ε (verifierOutput R) g = badFlag ε + 2 :=
      replicated_uniformCost A ε _ _ hn hg
    obtain ⟨l, hl, hmax⟩ := (H.peak g).1
    have hle : badFlag ε + 2 ≤ 1 := (hmax.trans hc).ge.trans (hu l hl)
    unfold badFlag at hle
    split at hle <;> norm_num at hle
  · intro he
    refine ⟨verifierOutput R, (verifier_member_iff V).mpr he, fun l hl => ?_⟩
    have hb : badFlag ε ≤ 1 := by
      unfold badFlag
      split <;> norm_num
    have hp := H.peak (verifierOutput R)
    rw [uniform_diagonal] at hp
    exact le_trans (hp.2 ⟨l, hl, rfl⟩) hb

/-- (101a) for an intermediate class T with the same upper class.
Instantiation with UP ∩ coUP requires its closure and verifier inputs. -/
theorem intermediate_gap {A T : RankClasses} (V : VerifierData A R)
    (W : VerifierData T R) (H : ObservationData ε (verifierOutput R) D m)
    (hsub : A.P ⊆ T.P) (hsame : T.N = A.N) :
    (tailObservationValue A D m - finiteObservationValue A D m) -
      (tailObservationValue T D m - finiteObservationValue T D m) =
        if A.P ≠ T.P ∧ T.P = A.N then 2 else 0 := by
  rw [observation_gap V H, observation_gap W H, hsame]
  by_cases ht : T.P = A.N
  · rw [ht]
    by_cases ha : A.P = A.N <;> simp [ha]
  · have ha : A.P ≠ A.N := by
      intro he
      apply ht
      apply Set.Subset.antisymm
      · rw [← hsame]
        exact T.subset
      · rw [← he]
        exact hsub
    simp [ha, ht]

end EmporerAllDimensions.HerglotzDynamics.Cross.Next
end
