import CanonicalURH.M149Transfer.Spine.Split181

/-! Consequences on synthetic inputs, independent of any registry. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace UniversalRHTransfer
open Filter

theorem cancelled176 {D I : Type*} (T : TaylorRows D I)
    (h : ∀ i y k, (T.tables i y 2).data k true = (T.tables i y 2).data k false) :
    T.toTests.Transfer176 := by
  intro i y
  refine ⟨2,⟨le_rfl,⟨1,rfl⟩⟩,Eventually.of_forall ?_⟩
  intro k
  let U := T.tables i y 2
  change U.toBlocks.score176 k ≤ 1
  apply (U.toBlocks.score176_le_iff k 1).mpr
  intro z hz
  apply (U.toBlocks.value176_bound k z hz).trans
  rw [Blocks.cost176, U.slice_cancel k (h i y k), mass_unitPoly]
  norm_num [penalty176]

/-- A single row and height defeats the transfer if each admissible
degree has violations at arbitrarily late levels. -/
theorem not_transfer176_iff {D I : Type*} {A : Tests D I} :
    ¬ A.Transfer176 ↔ ∃ i y, ∀ L, Allowed L → ∀ N : ℕ, ∃ k ≥ N,
      1 < (A.block i y L).score176 k := by
  constructor
  · intro hn
    by_contra ht
    apply hn
    intro i y
    by_contra hw
    apply ht
    refine ⟨i,y,?_⟩
    intro L hL N
    by_contra hk
    refine hw ⟨L,hL,eventually_atTop.2 ⟨N,?_⟩⟩
    intro k hN
    exact le_of_not_gt (fun h => hk ⟨k,hN,h⟩)
  · rintro ⟨i,y,hfail⟩ ht
    obtain ⟨L,hL,h⟩ := ht i y
    obtain ⟨N,hN⟩ := eventually_atTop.1 h
    obtain ⟨k,hk,hbad⟩ := hfail L hL N
    exact (not_le_of_gt hbad) (hN k hk)

/-- In contrast, the obstruction on the cuspidal sector is an entire tail. -/
theorem not_cuspidal181_iff {Row : Type*} {data : Cuspidal181.Data Row} :
    ¬ Cuspidal181.Test data ↔ ∃ r N, ∀ j ≥ N, 1 < Cuspidal181.signedBlock data r j := by
  constructor
  · intro hn
    by_contra ht
    apply hn
    intro r N
    by_contra hbad
    exact ht ⟨r,N,fun j hj => lt_of_not_ge (fun h => hbad ⟨j,hj,h⟩)⟩
  · rintro ⟨r,N,hN⟩ ht
    obtain ⟨j,hj,h⟩ := ht r N
    exact (not_le_of_gt (hN j hj)) h

end UniversalRHTransfer
end
