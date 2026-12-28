import GL2RankinSelbergProducts.Spine.Diagonal
import GL2RankinSelbergProducts.Spine.Factors

/-! Eight products for abstract coincident rows, thirteen otherwise.
The flags refer to the same functions on *all* prime powers. -/

set_option autoImplicit false
noncomputable section
namespace GL2RankinSelbergProducts
open GL2Improvement GL2Improvement.Boundary GL2PairingData

variable {V : Type*} {R : Places V} {x y : V × ℕ → ℝ} {s : Prop}

structure Eight (R : Places V) (x y : V × ℕ → ℝ) : Prop where
  oo : Entry R x y .one .one 1
  ou : Entry R x y .one .u 0
  ov : Entry R x y .one .v 0
  ow : Entry R x y .one .w 0
  uv : Entry R x y .u .v 0
  uw : Entry R x y .u .w 0
  vw : Entry R x y .v .w 0
  ww : Entry R x y .w .w 1

structure Extra (R : Places V) (x y : V × ℕ → ℝ) : Prop where
  oz : Entry R x y .one .z 0
  uz : Entry R x y .u .z 0
  vz : Entry R x y .v .z 0
  wz : Entry R x y .w .z 0
  zz : Entry R x y .z .z 1

structure Reduced (R : Places V) (x y : V × ℕ → ℝ) (s : Prop) : Prop where
  base : Eight R x y
  same : s → row x y .w = row x y .z
  extra : ¬s → Extra R x y

theorem Full.reduce (P : Full R x y s) : Reduced R x y s where
  base := {
    oo := P.diag .one
    ou := P.off .one .u (by simp [coincide])
    ov := P.off .one .v (by simp [coincide])
    ow := P.off .one .w (by simp [coincide])
    uv := P.off .u .v (by simp [coincide])
    uw := P.off .u .w (by simp [coincide])
    vw := P.off .v .w (by simp [coincide])
    ww := P.diag .w }
  same := P.same
  extra hn := {
    oz := P.off .one .z (by simp [coincide])
    uz := P.off .u .z (by simp [coincide])
    vz := P.off .v .z (by simp [coincide])
    wz := P.off .w .z (by simp [coincide, hn])
    zz := P.diag .z }

/-- Only the last row needs a branch split. -/
theorem Reduced.last (P : Reduced R x y s) :
    Entry R x y .one .z 0 ∧ Entry R x y .u .z 0 ∧
    Entry R x y .v .z 0 ∧ Entry R x y .z .z 1 := by
  by_cases hs : s
  · unfold Entry
    rw [← P.same hs]
    exact ⟨P.base.ow, P.base.uw, P.base.vw, P.base.ww⟩
  · have E := P.extra hs
    exact ⟨E.oz, E.uz, E.vz, E.zz⟩

theorem Reduced.diagonal (P : Reduced R x y s) :
    ∀ i, Entry R x y i i 1 := by
  obtain ⟨oz, _, _, zz⟩ := P.last
  intro i
  cases i with
  | one => exact P.base.oo
  | u => exact ⟨squareFactor (u := row x y .u) (w := row x y .w)
      (fun a => row_square (x a)) (Classical.choice P.base.oo)
      (Classical.choice P.base.ou) (Classical.choice P.base.ow)⟩
  | v => exact ⟨squareFactor (u := row x y .v) (w := row x y .z)
      (fun a => row_square (y a)) (Classical.choice P.base.oo)
      (Classical.choice P.base.ov) (Classical.choice oz)⟩
  | w => exact P.base.ww
  | z => exact zz

theorem Reduced.cross (P : Reduced R x y s) :
    ∀ i j, ¬coincide s i j → Entry R x y i j 0 := by
  obtain ⟨oz, uz, vz, _⟩ := P.last
  intro i j h
  cases i <;> cases j
  · exact (h (Or.inl rfl)).elim
  · exact P.base.ou
  · exact P.base.ov
  · exact P.base.ow
  · exact oz
  · exact P.base.ou.flip
  · exact (h (Or.inl rfl)).elim
  · exact P.base.uv
  · exact P.base.uw
  · exact uz
  · exact P.base.ov.flip
  · exact P.base.uv.flip
  · exact (h (Or.inl rfl)).elim
  · exact P.base.vw
  · exact vz
  · exact P.base.ow.flip
  · exact P.base.uw.flip
  · exact P.base.vw.flip
  · exact (h (Or.inl rfl)).elim
  · exact (P.extra (fun hs => h (Or.inr ⟨hs, Or.inl ⟨rfl, rfl⟩⟩))).wz
  · exact oz.flip
  · exact uz.flip
  · exact vz.flip
  · exact (P.extra (fun hs => h (Or.inr ⟨hs, Or.inr ⟨rfl, rfl⟩⟩))).wz.flip
  · exact (h (Or.inl rfl)).elim

theorem Reduced.full (P : Reduced R x y s) : Full R x y s :=
  ⟨P.same, P.diagonal, P.cross⟩

theorem pairing_iff_reduced : PD R x y s ↔ Reduced R x y s :=
  pairing_iff_full.trans ⟨Full.reduce, Reduced.full⟩

theorem equal_branch : PD R x y True ↔
    Eight R x y ∧ row x y .w = row x y .z := by
  rw [pairing_iff_reduced]
  exact ⟨fun p => ⟨p.base, p.same trivial⟩,
    fun h => ⟨h.1, fun _ => h.2, fun hn => (hn trivial).elim⟩⟩

theorem distinct_branch : PD R x y False ↔ Eight R x y ∧ Extra R x y := by
  rw [pairing_iff_reduced]
  exact ⟨fun p => ⟨p.base, p.extra id⟩,
    fun h => ⟨h.1, fun hf => hf.elim, fun _ => h.2⟩⟩

end GL2RankinSelbergProducts
end
