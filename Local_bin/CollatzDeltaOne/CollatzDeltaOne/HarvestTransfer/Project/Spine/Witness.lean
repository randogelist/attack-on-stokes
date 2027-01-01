import CollatzDeltaOne.HarvestTransfer.Project.Spine.Criteria
import CollatzDeltaOne.HarvestTransfer.Project.Spine.FiniteTest

/-! Relate the finite tests at every precision to the project's progression criterion. -/
namespace CollatzDeltaOne.HarvestTransfer.Project
open Finset
open CollatzDeltaOne.PrimeTransfer
set_option autoImplicit false
set_option maxHeartbeats 2400000

private theorem failures_le (m b n T : ℕ) :
    DensityCounts.count (fun i => ¬ CollatzAP.Terminates (m*i+b)) n ≤
      unresolved m b n T := by
  classical
  let p := fun i => ¬ CollatzAP.Terminates (m*i+b)
  have he : (DensityCounts.members p n).toFinset.card = DensityCounts.count p n :=
    List.toFinset_card_of_nodup (DensityCounts.members_nodup p n)
  change DensityCounts.count p n ≤ unresolved m b n T
  rw [← he]
  unfold unresolved
  apply card_le_card
  intro i hi
  obtain ⟨hl,hf⟩ := (DensityCounts.mem_members p n i).mp (List.mem_toFinset.mp hi)
  refine mem_filter.mpr ⟨mem_range.mpr hl, ?_⟩
  cases hs : seen T (m*i+b) with
  | false => rfl
  | true =>
    have hr := reaches_of_byTime ((seen_iff _ _).mp hs)
    exact (hf ((CollatzDensity.terminates_iff_ordinary _).mpr
      ((reachesOne_iff_ordinary _).mp hr))).elim

theorem witnesses_upper {m b : ℕ} (h : Witnesses m b) :
    DensityCounts.UpperDensityOne (fun i => CollatzAP.Terminates (m*i+b)) := by
  intro c hc N
  obtain ⟨n,T,ht⟩ := h (c+N) (by omega)
  rw [test, decide_eq_true_eq] at ht
  have hc' : c ≤ c + N := Nat.le_add_right c N
  have hN : N ≤ c + N := Nat.le_add_left N c
  exact ⟨n, hN.trans ht.1, lt_of_lt_of_le hc (hc'.trans ht.1), lt_of_le_of_lt
    (Nat.mul_le_mul hc' (failures_le m b n T)) ht.2⟩

private theorem all_by {m b : ℕ} (hb : 0 < b)
    (h : CollatzDensity.OrdinaryCollatz) (n : ℕ) :
    ∃ T : ℕ, ∀ i < n, byTime T (m*i+b) := by
  induction n with
  | zero => exact ⟨0,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ n ih =>
    obtain ⟨T,ht⟩ := ih
    obtain ⟨t,he⟩ := (reachesOne_iff_ordinary (m*n+b)).mpr (h _ (by omega))
    refine ⟨T+t,?_⟩
    intro i hi
    by_cases hn : i = n
    · subst i
      exact ⟨t, by omega, he⟩
    · obtain ⟨s,hs,hx⟩ := ht i (by omega)
      exact ⟨s, by omega, hx⟩

theorem ordinary_witnesses {m b : ℕ} (hb : 0 < b)
    (h : CollatzDensity.OrdinaryCollatz) : Witnesses m b := by
  intro k hk
  obtain ⟨T,ht⟩ := all_by (m := m) hb h k
  have he : (range k).filter (fun i => seen T (m*i+b) = false) = ∅ := by
    ext i
    constructor
    · intro hi
      obtain ⟨hi,hf⟩ := mem_filter.mp hi
      have hh := (seen_iff T (m*i+b)).mpr (ht i (mem_range.mp hi))
      rw [hh] at hf
      cases hf
    · intro hi
      exact (Finset.notMem_empty i hi).elim
  refine ⟨k,T,?_⟩
  rw [test, decide_eq_true_eq, unresolved, he, card_empty, Nat.mul_zero]
  exact ⟨le_rfl, hk⟩

theorem witness_iff (m b : ℕ) (hm : 0 < m) (hb : 0 < b) :
    Witnesses m b ↔ CollatzDensity.OrdinaryCollatz :=
  ⟨fun h => (Progressions.upper_iff m b hm hb).mp (witnesses_upper h),
    ordinary_witnesses hb⟩

end CollatzDeltaOne.HarvestTransfer.Project
