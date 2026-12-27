import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX41
import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX42
import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX44
import EmporerAllDimensions.HerglotzDynamics.Next.Spine.BX46

/-! The same location record on matrices, shift projections and raw orbits. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next
open Filter Topology
open scoped Classical

theorem CERTIFICATE_SITE (C : DiskCertificates) :
    (C.location.Line ↔ sample (origin C.location.rows) = 0) ∧
    (C.location.Line ↔ origin C.location.rows = basePoint) :=
  ⟨line_iff_site _ C.rows_mono 0, line_iff_origin _ C.rows_mono⟩

/-- Raw decay and a persistent support indicator are compatible. -/
theorem SUPPORT_OBSTRUCTION {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (B : Blocks H) {W T : H →L[ℝ] H} (h : BackShift B W T)
    (C : DiskCertificates) (z : H) (hz : supportBits B z = frame C.location.rows 0) :
    Tendsto (fun t => T^[t] z) atTop (𝓝 0) ∧
    (∀ t, ‖B.proj (supportBits B (T^[t] z))‖ = if C.location.Line then 0 else 1) ∧
    (∀ t, C.location.Line ↔ sample (shift^[t] (origin C.location.rows)) = 0) := by
  refine ⟨backward_decay B h z, ?_, line_iff_site _ C.rows_mono⟩
  intro t
  rw [arithmetic_orbit B h z _ hz]
  exact projection_indicator B _ C.rows_mono t

theorem FIELD_CERTIFICATE_SITE (A : FieldSearch) :
    (A.allLine ↔ sample (chart (binaryCube A.record)) = 0) ∧
    (A.allLine ↔ baseMass A.flags = 0) :=
  ⟨A.line_iff_sample, A.line_iff_mass⟩

end EmporerAllDimensions.HerglotzDynamics.Cross.Next
end
