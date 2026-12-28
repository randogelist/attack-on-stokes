import GL2FixedGap.Spine.Defs

/-! BX01. Expand the raw moments using only linear combinations of Gram entries.
The common part of the table does not require distinct fourth rows. -/

set_option autoImplicit false
noncomputable section
namespace GL2FixedGap
open GL2Improvement

variable {ι : Type*} {M : ℝ → (ι → ℝ) →ₗ[ℝ] ℝ} {x y : ι → ℝ} {s : Prop}

set_option maxHeartbeats 600000 in
private theorem single_moments (mass : Moment M (fun _ => 1) 1)
    (u : Moment M (fun i => adj (x i)) 0)
    (w : Moment M (fun i => fourth (x i)) 0)
    (uw : Moment M (fun i => adj (x i) * fourth (x i)) 0)
    (ww : Moment M (fun i => fourth (x i) * fourth (x i)) 1) :
    Moment M x 1 ∧ Moment M (fun i => x i ^ 2) 2 ∧
      Moment M (fun i => x i ^ 3) 5 ∧ Moment M (fun i => x i ^ 4) 14 := by
  have h₁ : Moment M x 1 := by
    apply (u.add mass).changeRow
    · intro i
      unfold adj
      ring
    · norm_num
  have h₂ : Moment M (fun i => x i ^ 2) 2 := by
    apply ((w.add (h₁.scale 3)).sub mass).changeRow
    · intro i
      unfold fourth
      ring
    · norm_num
  have h₃ : Moment M (fun i => x i ^ 3) 5 := by
    apply (((uw.add (h₂.scale 4)).sub (h₁.scale 4)).add mass).changeRow
    · intro i
      unfold adj fourth
      ring
    · norm_num
  refine ⟨h₁, h₂, h₃, ?_⟩
  have a := (ww.add (h₃.scale 6)).sub (h₂.scale 11)
  apply ((a.add (h₁.scale 6)).sub mass).changeRow
  · intro i
    unfold fourth
    ring
  · norm_num

set_option maxHeartbeats 1200000 in
/-- Every common moment in the two ordered tables, including the fourth
moments used by the hand proof. -/
theorem BX01 (G : GramAt M x y s) : Raw M x y := by
  obtain ⟨hx, hx₂, hx₃, hx₄⟩ := single_moments (x := x) G.unitMass
    (by simpa [row, target, coincide] using G.entry .u .one)
    (by simpa [row, target, coincide] using G.entry .w .one)
    (by simpa [row, target, coincide] using G.entry .u .w)
    (by simpa [row, target, coincide] using G.entry .w .w)
  obtain ⟨hy, hy₂, hy₃, hy₄⟩ := single_moments (x := y) G.unitMass
    (by simpa [row, target, coincide] using G.entry .v .one)
    (by simpa [row, target, coincide] using G.entry .z .one)
    (by simpa [row, target, coincide] using G.entry .v .z)
    (by simpa [row, target, coincide] using G.entry .z .z)
  have hxy : Moment M (fun i => x i * y i) 1 := by
    apply ((((G.entry .u .v).add hx).add hy).sub G.unitMass).changeRow
    · intro i
      simp only [row, adj]
      ring
    · simp [target, coincide] <;> norm_num
  refine ⟨G.unitMass, hx, hx₂, hx₃, hx₄, hy, hy₂, hy₃, hy₄, hxy, ?_, ?_⟩
  · have a := ((G.entry .w .v).add hx₂).add (hxy.scale 3)
    apply (((a.sub (hx.scale 3)).sub hy).add G.unitMass).changeRow
    · intro i
      simp only [row, adj, fourth]
      ring
    · simp [target, coincide] <;> norm_num
  · have a := ((G.entry .u .z).add hy₂).add (hxy.scale 3)
    apply (((a.sub (hy.scale 3)).sub hx).add G.unitMass).changeRow
    · intro i
      simp only [row, adj, fourth]
      ring
    · simp [target, coincide] <;> norm_num

theorem Raw.swap (T : Raw M x y) : Raw M y x := by
  refine ⟨T.mass, T.y1, T.y2, T.y3, T.y4, T.x1, T.x2, T.x3, T.x4, ?_, ?_, ?_⟩
  · exact T.xy.changeRow (fun i => mul_comm _ _) rfl
  · exact T.xy2.changeRow (fun i => mul_comm _ _) rfl
  · exact T.x2y.changeRow (fun i => mul_comm _ _) rfl

set_option maxHeartbeats 600000 in
/-- The only entry of the directional table that changes under coincidence. -/
theorem BX01_coincident (G : GramAt M x y s) (hs : s) :
    Moment M (fun i => x i ^ 2 * y i ^ 2) 5 := by
  have T := GL2FixedGap.BX01 G
  have a := ((G.entry .w .z).add (T.x2y.scale 3)).add (T.xy2.scale 3)
  have b := ((a.sub T.x2).sub T.y2).sub (T.xy.scale 9)
  apply (((b.add (T.x1.scale 3)).add (T.y1.scale 3)).sub T.mass).changeRow
  · intro i
    simp only [row, fourth]
    ring
  · simp [target, coincide, hs] <;> norm_num

end GL2FixedGap
end
