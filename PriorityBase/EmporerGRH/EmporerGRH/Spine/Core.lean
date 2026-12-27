import EmporerGRH.Spine.Primitive
import EmporerGRH.Spine.Window
import EmporerAllDimensions.HerglotzDynamics.Next.main

/-! The two exact strip predicates and their BX39 certificates.
No use of the project's GRH proof in this module. -/
set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet

def Zeros (p : Bool) (z : ℂ) : Prop :=
  0 < z.re ∧ z.re < 1 ∧ ∃ (q : ℕ) (hq : NeZero q),
    letI : NeZero q := hq
    ∃ χ : DirichletCharacter ℂ q, (p = true → χ.IsPrimitive) ∧ χ.LFunction z = 0

def Line (P : ℂ → Prop) : Prop := ∀ z, P z → z.re = 1/2

theorem strip (p : Bool) (z : ℂ) (h : Zeros p z) : 0 < z.re ∧ z.re < 1 :=
  ⟨h.1,h.2.1⟩

theorem full_line : DirichletLZerosOnLine ↔ Line (Zeros false) := by
  constructor
  · rintro h z ⟨hl,hu,q,inst,χ,_,hz⟩
    letI : NeZero q := inst
    exact h q χ z hl hu hz
  · intro h q inst χ z hl hu hz
    exact h z ⟨hl,hu,q,inst,χ,by simp,hz⟩

theorem primitive_line : PrimitiveDirichletLZerosOnLine ↔ Line (Zeros true) := by
  constructor
  · rintro h z ⟨hl,hu,q,inst,χ,hp,hz⟩
    letI : NeZero q := inst
    exact h q χ (hp rfl) z hl hu hz
  · intro h q inst χ hp z hl hu hz
    exact h z ⟨hl,hu,q,inst,χ,fun _ => hp,hz⟩

/-- The actual sets of zero locations agree, before invoking GRH. -/
theorem same_zeros : Zeros false = Zeros true := by
  funext z
  apply propext
  constructor
  · rintro ⟨hl,hu,q,inst,χ,_,hz⟩
    letI : NeZero q := inst
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hne : z ≠ 1 := by
      intro he
      rw [he, Complex.one_re] at hu
      exact lt_irrefl _ hu
    refine ⟨hl,hu,χ.conductor,inferInstance,χ.primitiveCharacter,
      fun _ => χ.primitiveCharacter_isPrimitive,?_⟩
    apply (changeLevel_zero_iff χ.conductor_dvd_level χ.primitiveCharacter hl (Or.inr hne)).mp
    rw [χ.changeLevel_primitiveCharacter]
    exact hz
  · rintro ⟨hl,hu,q,inst,χ,_,hz⟩
    exact ⟨hl,hu,q,inst,χ,by simp,hz⟩

def certificate (p : Bool) := windowCert (Zeros p) (strip p)

theorem same_certificate : certificate false = certificate true := by
  unfold certificate
  exact congrArg (fun Z : {Z : ℂ → Prop // ∀ z, Z z → 0 < z.re ∧ z.re < 1} =>
    windowCert Z.val Z.property)
    (show (⟨Zeros false, strip false⟩ : {Z : ℂ → Prop // ∀ z, Z z → 0 < z.re ∧ z.re < 1}) =
      ⟨Zeros true, strip true⟩ from Subtype.ext same_zeros)

theorem full_cert : DirichletLZerosOnLine ↔ (certificate false).location.Line :=
  full_line.trans (windowCert_line _ (strip false)).symm

theorem primitive_cert : PrimitiveDirichletLZerosOnLine ↔ (certificate true).location.Line :=
  primitive_line.trans (windowCert_line _ (strip true)).symm

theorem full_iff_site (t : ℕ) : DirichletLZerosOnLine ↔
    sample (shift^[t] (origin (certificate false).location.rows)) = 0 :=
  full_cert.trans (line_iff_site _ (certificate false).rows_mono t)

theorem primitive_iff_origin : PrimitiveDirichletLZerosOnLine ↔
    origin (certificate true).location.rows = basePoint :=
  primitive_cert.trans (CERTIFICATE_SITE _).2

#print axioms same_certificate
#print axioms full_iff_primitive
#print axioms full_iff_site
#print axioms full_iff_window_bounds
#print axioms characterWindow_test_iff

end EmporerAllDimensions.HerglotzDynamics.Cross.Next.Dirichlet
end
