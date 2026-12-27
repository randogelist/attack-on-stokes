import EmporerGRH.Spine.Core
import Main

/-! The compact project theorem enters only at this stage. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet

theorem compact_line (p : Bool) : (certificate p).location.Line := by
  cases p with
  | false => exact full_cert.mp _root_.LFunction_eq_zero_re
  | true => exact primitive_cert.mp (full_iff_primitive.mp _root_.LFunction_eq_zero_re)

theorem compact_bounds (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (i : ℕ) :
    windowLowerBound χ i :=
  full_iff_window_bounds.mp _root_.LFunction_eq_zero_re q χ i

theorem compact_character_site (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℕ) :
    sample (shift^[t] (origin (characterWindowCert χ).location.rows)) = 0 :=
  (line_iff_site _ (characterWindowCert χ).rows_mono t).mp
    ((characterWindow_line_iff χ).mpr (compact_bounds q χ))

#print axioms _root_.LFunction_eq_zero_re
#print axioms compact_line
#print axioms compact_bounds
#print axioms compact_character_site

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
end
