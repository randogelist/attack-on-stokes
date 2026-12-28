import RoyalCourtWOB.PrimeReal.Spine.Placement

/-! A second reserve with only a finite overlap handles (57). -/
namespace RoyalCourtWOB.PrimeReal

open scoped Classical
noncomputable section
set_option autoImplicit false

theorem Slices.partner (a : Slices) (h : PrimeEstimates) :
    ∃ b : Slices, (a.stock ∩ b.stock).Finite := by
  let T (k : ℕ) := rootBlock (blockEnd k) \ a.chunk k
  have largeT (k : ℕ) : 2^17 + 2 ≤ (T k).card := by
    unfold T
    rw [Finset.card_sdiff_of_subset (a.spec k).1,(a.spec k).2.1]
    have hn := h.twice k
    omega
  choose s u v hs using fun k => PrimeEstimates.carve (T k) (largeT k)
  have spec (k : ℕ) : s k ⊆ rootBlock (blockEnd k) ∧ (s k).card = 2^17 ∧
      u k ∈ rootBlock (blockEnd k) ∧ u k ∉ s k ∧
      v k ∈ rootBlock (blockEnd k) ∧ v k ∉ s k ∧ u k ≠ v k := by
    obtain ⟨sub,card,hu,hu',hv,hv',hne⟩ := hs k
    exact ⟨fun _ hr => (Finset.mem_sdiff.mp (sub hr)).1,card,
      (Finset.mem_sdiff.mp hu).1,hu',(Finset.mem_sdiff.mp hv).1,hv',hne⟩
  let b : Slices := ⟨s,u,v,spec⟩
  refine ⟨b,(Set.finite_Iic ((2:ℕ)^50)).subset ?_⟩
  rintro r ⟨ha,hb⟩
  rcases hb with hh | ⟨k,hk⟩
  · exact hh.2
  · have hm := Finset.mem_sdiff.mp ((hs k).1 hk)
    exact (a.stock_miss hm.1 hm.2 ha).elim

theorem BX35_collision_from_estimates (h : PrimeEstimates) {U : Family}
    (hu : Ultra U) (hf : Free U) (hr : U {r | Root r}) :
    ∃ A B : Set ℕ, (∀ r ∈ A, Root r) ∧ (∀ r ∈ B, Root r) ∧
      mass A = 1/2 ∧ mass B = 1/2 ∧ U A ∧ ¬ U B := by
  obtain ⟨a⟩ := h.data
  obtain ⟨b,hab⟩ := a.partner h
  obtain ⟨p,hp,_,_⟩ := a.positions h
  obtain ⟨q,hq,_,_⟩ := b.positions h
  apply BX35_collision hu hf hr p.reserve q.reserve
  · rw [hp,hq]
    exact hab
  · rw [hp]
    exact fun _ hroot hmiss => lt_of_not_ge (fun hl => hmiss (Or.inl ⟨hroot,hl⟩))
  · rw [hq]
    exact fun _ hroot hmiss => lt_of_not_ge (fun hl => hmiss (Or.inl ⟨hroot,hl⟩))

end
end RoyalCourtWOB.PrimeReal
