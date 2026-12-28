import RoyalCourtHistory.BX70

/-! The precise boundedness and cofinality conclusions of BX40 and BX70. -/
set_option autoImplicit false
namespace RoyalCourtHistory.Supply
noncomputable section
open scoped Cardinal

theorem cone_bound (B : Set Orbit) (u : Orbit) (h : ∀ b ∈ B, b ≤ u) : #B ≤ 𝔠 := by
  let f (g : ℕ → ℕ) := cls (image (rep u) g)
  have sub : B ⊆ Set.range f := by
    intro b hb
    obtain ⟨g,hg⟩ := rep_le.mp (h b hb)
    exact ⟨g,(congrArg cls hg.eq).trans (cls_rep b)⟩
  have hn : #(ℕ → ℕ) ≤ 𝔠 := by
    rw [← Cardinal.power_def, Cardinal.mk_nat]
    exact (Cardinal.power_le_power_right Cardinal.aleph0_le_continuum).trans_eq
      Cardinal.continuum_power_aleph0
  exact (Cardinal.mk_le_mk_of_subset sub).trans (small_range f hn)

theorem BX40_bounded_iff (B : Set Orbit) : BddAbove B ↔ #B ≤ 𝔠 := by
  constructor
  · rintro ⟨u,hu⟩
    exact cone_bound B u (fun _ hb => hu hb)
  · intro hb
    obtain ⟨m,hm⟩ := BX40 B (hb.trans_eq idx_size.symm)
    refine ⟨cls (m.pt ∅),?_⟩
    intro u hu
    exact (hm ∅ u hu).le

theorem orbit_size : #Orbit = 2 ^ 𝔠 :=
  (Cardinal.mk_congr asOrbit).symm.trans ROYAL_COURT_SYMMETRY_CARDINAL_ZFC

/-- Fewer than 2^𝔠 cones of cardinality at most 𝔠 cannot cover all orbits. -/
theorem cofinal_lower {D : Type} (f : D → Orbit)
    (h : ∀ u, ∃ i, u ≤ f i) : 2 ^ 𝔠 ≤ #D := by
  let κ := max 𝔠 #D
  have hc : 𝔠 ≤ κ := le_max_left _ _
  have sub : (Set.univ : Set Orbit) ⊆ ⋃ i, Set.Iic (f i) := by
    intro u _
    obtain ⟨i,hi⟩ := h u
    exact Set.mem_iUnion.mpr ⟨i,hi⟩
  have hb : #(Set.univ : Set Orbit) ≤ κ :=
    (Cardinal.mk_le_mk_of_subset sub).trans (small_family
      (Cardinal.aleph0_le_continuum.trans hc) (le_max_right _ _)
      (fun i => Set.Iic (f i)) (fun i =>
        (cone_bound (Set.Iic (f i)) (f i) (fun _ hu => hu)).trans hc))
  rw [Cardinal.mk_univ,orbit_size] at hb
  by_contra hn
  exact (not_le_of_gt (max_lt (Cardinal.cantor 𝔠) (lt_of_not_ge hn))) hb

theorem BX40_cofinality : Order.cof Orbit = 2 ^ 𝔠 := by
  obtain ⟨s,hs,he⟩ := Order.exists_cof_eq Orbit
  apply le_antisymm ((Order.cof_le_cardinalMk _).trans_eq orbit_size)
  rw [← he]
  apply cofinal_lower (fun i : ↥s => i.val)
  intro u
  obtain ⟨v,hv,h⟩ := hs u
  exact ⟨⟨v,hv⟩,h⟩

theorem BX70_cofinality {I : Type} [LinearOrder I] (hc : Order.cof I = Cardinal.aleph 1)
    (s : I → Orbit) (hs : Coherent s) : Order.cof ↥(InHistory (Set.range s)) = 2 ^ 𝔠 := by
  let E := InHistory (Set.range s)
  obtain ⟨S,hS,hup,_⟩ := ROYAL_COURT_OMEGA_ONE_ORDER_ISOMORPHISM hc s hs
  obtain ⟨d,hd,he⟩ := Order.exists_cof_eq ↥E
  refine le_antisymm ((Order.cof_le_cardinalMk _).trans_eq
    (ROYAL_COURT_OMEGA_ONE_CARDINAL hc s hs)) ?_
  change 2 ^ 𝔠 ≤ Order.cof ↥E
  rw [← he]
  apply cofinal_lower (fun i : ↥d => i.val.val)
  intro u
  obtain ⟨v,hv,hu⟩ := hup u
  obtain ⟨w,hw,h⟩ := hd ⟨v,hS hv⟩
  exact ⟨⟨w,hw⟩,le_trans hu (show v ≤ w.val from h)⟩

end
end RoyalCourtHistory.Supply
