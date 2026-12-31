import CollatzDeltaOne.main
import CollatzMonks.Spine.Definitions

namespace CollatzMonks.R3
open Filter

lemma orbit_eq (t n : ℕ) : CollatzDensity.ordinaryOrbit t n = C^[t] n := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [CollatzDensity.ordinaryOrbit, Function.iterate_succ_apply', ih] <;> rfl

lemma pred_iff (n : ℕ) :
    CollatzDensity.Predecessor 1 n ↔ 0 < n ∧ Hit n := by
  simp only [CollatzDensity.Predecessor, Hit, orbit_eq]

private noncomputable def nativeSet (N : ℕ) : Finset ℕ :=
  ⟨DensityCounts.members (CollatzDensity.Predecessor 1) (N+1),
   DensityCounts.members_nodup _ _⟩

private lemma native_mem (N n : ℕ) :
    n ∈ nativeSet N ↔ n < N+1 ∧ 0 < n ∧ Hit n := by
  change n ∈ DensityCounts.members (CollatzDensity.Predecessor 1) (N+1) ↔ _
  rw [DensityCounts.mem_members, pred_iff]

theorem count_eq (N : ℕ) :
    A N = DensityCounts.count (CollatzDensity.Predecessor 1) (N+1) := by
  classical
  unfold A
  change _ = (nativeSet N).card
  refine Finset.card_bij (fun i _ => i+1) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hiN, hh⟩ := Finset.mem_filter.mp hi
    have := Finset.mem_range.mp hiN
    exact (native_mem N _).mpr ⟨by omega, by omega, hh⟩
  · intro i _ j _ h
    exact Nat.succ.inj h
  · intro n hn
    obtain ⟨hnN, hn0, hh⟩ := (native_mem N n).mp hn
    have he : n-1+1 = n := by omega
    refine ⟨n-1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, he⟩
    rw [he]
    exact hh

def Nonvanishing : Prop :=
  ¬ Tendsto CollatzDeltaOne.share atTop (nhds 0)

theorem native_positive (hne : Nonvanishing) : CX_POS := by
  obtain ⟨δ, hd, _, ht⟩ := CollatzDeltaOne.prefix_limit
  have ht' : Tendsto CollatzDeltaOne.share atTop (nhds δ) := ht
  have hpos : 0 < δ := by
    rcases hd.eq_or_lt with he | h
    · subst δ
      exact False.elim (hne ht')
    · exact h
  refine ⟨δ, hpos, ?_⟩
  simp only [count_eq]
  exact ht

theorem nonvanishing_of_native
    (hp : CollatzDensity.COLLATZ_POSITIVE_NATURAL_DENSITY) : Nonvanishing := by
  obtain ⟨δ, hd, _, ht⟩ := hp
  have ht' : Tendsto CollatzDeltaOne.share atTop (nhds δ) := ht
  intro hz
  exact hd.ne' (tendsto_nhds_unique ht' hz)

end CollatzMonks.R3
