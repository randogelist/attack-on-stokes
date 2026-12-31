import CollatzDeltaOne.Monks.OneCX.main
import CollatzMonks.R4.main
import CollatzDeltaOne.PrimeTransfer.Progressions.Progression

/-!
Comparison of the OneCX and R4 criteria for ordinary Collatz.
The equivalences leave the cofinal arithmetic estimates open.
-/
namespace CollatzMonks.JointAssessment
open Filter Topology
set_option autoImplicit false

theorem nonvanishing : R3.Nonvanishing :=
  R3.nonvanishing_of_native CollatzDeltaOne.Monks.OneCX.positive_density

theorem hit_iff (n : ℕ) : Hit n ↔ CollatzDensity.OrdinaryTerminates n := by
  simp only [Hit, CollatzDensity.OrdinaryTerminates, R3.orbit_eq]

theorem ordinary_iff : Collatz ↔ CollatzDensity.OrdinaryCollatz := by
  exact ⟨fun h n hn => (hit_iff n).mp (h n hn),
         fun h n hn => (hit_iff n).mpr (h n hn)⟩

theorem relaxed_iff : R4.Relaxed ↔ Collatz :=
  ⟨R4.main nonvanishing, fun h => R4.relax (R4.power_of_collatz h)⟩

theorem same_question : CollatzDeltaOne.Monks.CX_arith ↔ R4.Relaxed :=
  CollatzDeltaOne.Monks.OneCX.arith_iff_collatz.trans
    (ordinary_iff.symm.trans relaxed_iff.symm)

theorem power_iff_one : R4.CX_ARITH_POWER ↔
    Tendsto CollatzDeltaOne.share atTop (𝓝 1) :=
  (R4.power_iff nonvanishing).trans
    (ordinary_iff.trans CollatzDeltaOne.PrimeTransfer.Component.ordinary_iff.symm)

/-- Only a small fraction of finite misses is needed, at one large scale
per precision. Neither a power saving nor the eventual count A occurs. -/
def FewMisses : Prop :=
  ∀ k L : ℕ, 0 < k → ∃ N T : ℕ, L ≤ N ∧ k * B T N < N

theorem permanent_le (N T : ℕ) :
    DensityCounts.count (fun i => ¬ CollatzAP.Terminates (3*i+2)) N ≤ B T N := by
  rw [DensityCounts.count, ← List.toFinset_card_of_nodup (DensityCounts.members_nodup _ _)]
  apply R4.count_failed
  intro i hi
  obtain ⟨hiN, hf⟩ := (DensityCounts.mem_members _ _ _).mp (List.mem_toFinset.mp hi)
  refine ⟨?_,hiN⟩
  intro h
  exact hf ((CollatzDensity.terminates_iff_ordinary (3*i+2)).mpr ((hit_iff (P i)).mp h))

theorem few_iff : FewMisses ↔ CollatzDensity.OrdinaryCollatz := by
  constructor
  · intro h
    apply (CollatzDeltaOne.PrimeTransfer.Progressions.upper_iff 3 2
      (by decide) (by decide)).mp
    intro k hk L
    obtain ⟨N,T,hN,hB⟩ := h k L hk
    exact ⟨N,hN,lt_of_le_of_lt (Nat.zero_le _) hB,
      lt_of_le_of_lt (Nat.mul_le_mul_left k (permanent_le N T)) hB⟩
  · intro h k L _
    obtain ⟨T,hT⟩ := R4.zero_deadline (ordinary_iff.mpr h) (L+1)
    refine ⟨L+1,T,Nat.le_succ _,?_⟩
    rw [hT T le_rfl, Nat.mul_zero]
    exact Nat.succ_pos _

theorem few_iff_sparse : FewMisses ↔ R4.Sparse :=
  few_iff.trans (ordinary_iff.symm.trans R4.sparse_iff.symm)

/-- A failure forces a linear lower bound at every sufficiently large
cutoff and every deadline, strengthening the power obstruction. -/
theorem linear_obstruction (h : ¬ Collatz) :
    ∃ c L : ℕ, 0 < c ∧ ∀ N ≥ L, ∀ T : ℕ, N ≤ c * B T N := by
  have hn : ¬ CollatzAP.Collatz :=
    fun ht => h (ordinary_iff.mpr (CollatzDensity.collatz_iff_ordinary.mp ht))
  have hex : ∃ n : ℕ, CollatzDensity.Bad n := by
    by_contra hb
    apply hn
    intro n hp
    by_contra hf
    exact hb ⟨n,hp,hf⟩
  obtain ⟨n,hn'⟩ := hex
  obtain ⟨c,hc,L,hl⟩ := CollatzDeltaOne.PrimeTransfer.Progressions.failures
    hn' 3 2 (by decide)
  exact ⟨c,L,hc,fun N hN T =>
    (hl N hN).trans (Nat.mul_le_mul_left c (permanent_le N T))⟩

#print axioms nonvanishing
#print axioms same_question
#print axioms power_iff_one
#print axioms few_iff
#print axioms few_iff_sparse
#print axioms linear_obstruction
end CollatzMonks.JointAssessment

namespace CollatzDeltaOne.Monks.JointAssessment
set_option autoImplicit false

/-- At a dense input, the difference test imposes no extra restriction. -/
theorem at_dense {J N T : ℕ} (hd : 4*N ≤ J * (indices N T).card) (R h : ℕ) :
    h ∈ exceptions J N T R ↔
      h ≤ N ∧ 0 < h ∧ h % 3 ≠ 0 ∧ J*h ≤ N ∧ ¬ hitBy R h := by
  rw [exceptions, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hl,hp,hu,hs,_,hf⟩
    exact ⟨hl,hp,hu,hs,hf⟩
  · rintro ⟨hl,hp,hu,hs,hf⟩
    have hsub : ∀ i ∈ indices N T, i < N :=
      fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact ⟨hl,hp,hu,hs,many_starts hsub hd hs,hf⟩

/-- For any input deadline there is a later deadline after which all
exceptions that remain are permanent failures. -/
theorem exhaust {J : ℕ} (hj : 0 < J) (N T : ℕ) :
    ∃ R ≥ T, exceptions J N T R ⊆ badPrefix (N/J) := by
  classical
  let S := (Finset.range (N+1)).filter CollatzDensity.OrdinaryTerminates
  obtain ⟨t,ht⟩ := finite_deadline S (fun n => n)
    (fun n hn => (Finset.mem_filter.mp hn).2)
  refine ⟨max T t,le_max_left _ _,?_⟩
  intro n hn
  obtain ⟨hl,hp,hu,hs,_,hf⟩ := Finset.mem_filter.mp hn
  refine mem_badPrefix.mpr ⟨(Nat.le_div_iff_mul_le hj).mpr (by rwa [Nat.mul_comm]),
    hp,hu,?_⟩
  intro he
  have hnS : n ∈ S := Finset.mem_filter.mpr ⟨hl,he⟩
  obtain ⟨a,ha,ha'⟩ := (hitBy_iff t n).mp (ht n hnS)
  exact hf ((hitBy_iff _ _).mpr ⟨a,ha.trans (le_max_right T t),ha'⟩)

/-- At every large enough N, the worst input deadline and best later
output deadline count exactly the permanent failures coprime to 3
through N/J. The threshold q and multiplier k are arbitrary. -/
theorem exact_threshold :
    ∃ J N₀ : ℕ, 0 < J ∧ ∀ N ≥ N₀, ∀ k q : ℕ,
      (∀ T : ℕ, ∃ R ≥ T, k * (exceptions J N T R).card < q) ↔
        k * (badPrefix (N/J)).card < q := by
  obtain ⟨c,hc,N₀,hcN⟩ := OneCX.dense_indices
  let J := 4*c
  have hj : 0 < J := Nat.mul_pos (by decide) hc
  refine ⟨J,N₀,hj,?_⟩
  intro N hN k q
  constructor
  · intro h
    obtain ⟨T,ht⟩ := hcN N hN
    have hd : 4*N ≤ J * (indices N T).card := by
      dsimp [J]
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 4 ht
    obtain ⟨R,_,hr⟩ := h T
    have hs := bad_subset hj hd (Nat.mul_div_le N J) R
    exact lt_of_le_of_lt (Nat.mul_le_mul_left k (Finset.card_le_card hs)) hr
  · intro h T
    obtain ⟨R,hr,hs⟩ := exhaust hj N T
    exact ⟨R,hr,lt_of_le_of_lt (Nat.mul_le_mul_left k (Finset.card_le_card hs)) h⟩

#print axioms at_dense
#print axioms exact_threshold
end CollatzDeltaOne.Monks.JointAssessment
