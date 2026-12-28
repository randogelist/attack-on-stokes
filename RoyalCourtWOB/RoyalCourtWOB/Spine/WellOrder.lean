import RoyalCourtWOB.Spine.Objects

/-! Transfer an external order on the specified ground base to the
well-order test over subobjects belonging to the inner class. -/
namespace RoyalCourtWOB.Codes

set_option autoImplicit false
noncomputable section

theorem order_iff {B : Family} {r : BaseRel} {s t : Set ℕ}
    (hs : B s) (ht : B t) :
    ZFSet.pair (realCode s) (realCode t) ∈ orderCode B r ↔ r s t := by
  rw [mem_order]
  constructor
  · rintro ⟨a, b, _, _, hr, ha, hb⟩
    have ha' := realCode_injective ha
    have hb' := realCode_injective hb
    subst a
    subst b
    exact hr
  · intro h
    exact ⟨s, t, hs, ht, h, rfl, rfl⟩

theorem encode_order {M : Z → Prop} {B : Family} {r : BaseRel}
    (h : OrdersBase B r) : ObjectOrder M (familyCode B) (orderCode B r) where
  typed := by
    intro z hz
    unfold orderCode at hz
    obtain ⟨p, hp⟩ := ZFSet.mem_range.mp hz
    subst z
    exact ZFSet.pair_mem_prod.mpr
      ⟨mem_coded_iff.mpr p.2.1, mem_coded_iff.mpr p.2.2.1⟩
  total := by
    intro x y hx hy
    obtain ⟨s, hs, h₁⟩ := mem_familyCode.mp hx
    obtain ⟨t, ht, h₂⟩ := mem_familyCode.mp hy
    subst x
    subst y
    rw [order_iff hs ht, order_iff ht hs]
    exact h.total s t hs ht
  antisymm := by
    intro x y hx hy hxy hyx
    obtain ⟨s, hs, h₁⟩ := mem_familyCode.mp hx
    obtain ⟨t, ht, h₂⟩ := mem_familyCode.mp hy
    subst x
    subst y
    exact congrArg realCode
      (h.antisymm s t hs ht ((order_iff hs ht).mp hxy) ((order_iff ht hs).mp hyx))
  trans := by
    intro x y z hx hy hz hxy hyz
    obtain ⟨s, hs, h₁⟩ := mem_familyCode.mp hx
    obtain ⟨t, ht, h₂⟩ := mem_familyCode.mp hy
    obtain ⟨u, hu, h₃⟩ := mem_familyCode.mp hz
    subst x
    subst y
    subst z
    exact (order_iff hs hu).mpr
      (h.trans s t u hs ht hu ((order_iff hs ht).mp hxy) ((order_iff ht hu).mp hyz))
  least := by
    intro C _ hsub hn
    obtain ⟨x, hx⟩ := hn
    obtain ⟨a, _, ha⟩ := mem_familyCode.mp (hsub hx)
    subst x
    have hC : ∀ s, readFamily C s → B s :=
      fun _ hs => mem_coded_iff.mp (hsub hs)
    obtain ⟨s, hs, hmin⟩ := h.least (readFamily C) hC ⟨a, hx⟩
    refine ⟨realCode s, hs, ?_⟩
    intro y hy
    obtain ⟨t, ht, hty⟩ := mem_familyCode.mp (hsub hy)
    subst y
    exact (order_iff (hC s hs) ht).mpr (hmin t hy)

theorem wob_to_objects {M : Z → Prop} (h : UFWob (house M)) :
    ObjectWob M := by
  obtain ⟨U, B, r, hU, hB, hr, hu, hf, hb, ho⟩ := h
  refine ⟨familyCode U, familyCode B, orderCode B r, hU, hB, hr,
    encode_ultra hu, ?_, code_subset.mpr hb.1, ?_, encode_order ho⟩
  · intro n hn
    rw [← realCode_singleton] at hn
    exact hf _ (mem_coded_iff.mp hn) (Set.finite_singleton n)
  · intro x hx
    obtain ⟨s, hs, he⟩ := mem_familyCode.mp hx
    subst x
    obtain ⟨t, ht, hsub⟩ := hb.2 s hs
    exact ⟨realCode t, mem_coded_iff.mpr ht, realCode_subset.mpr hsub⟩

end
end RoyalCourtWOB.Codes
