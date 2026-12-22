import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT.Spine.Dirichlet

/-!
# UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT

Fix one real a > 1/2 before quantifying over the primitive characters.
This is an equivalence. Neither side is asserted separately.
-/

set_option autoImplicit false
noncomputable section

open TheEndOfRH

/-- At each single admissible shift, simultaneous vanishing of the RR defects
is equivalent to the project's literal primitive Dirichlet GRH. -/
theorem UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT (a : ℝ) (ha : 1/2 < a) :
    TheEndOfRH.DIRICHLET_GRH ↔
      ∀ d : TheEndOfRH.PrimitiveDirichletFactor, UniversalRR.defect d a = 0 := by
  constructor
  · intro h d
    letI : NeZero d.modulus := d.nonzero
    exact (UniversalRR.character_iff d a ha).mp (h d.modulus d.character d.primitive)
  · intro h q inst χ hp s h0 h1 hz
    let d : PrimitiveDirichletFactor := ⟨q, inst, χ, hp⟩
    exact (UniversalRR.character_iff d a ha).mpr (h d) s h0 h1 hz

namespace UniversalRR

/-- The same quantifier order with the conductor and character displayed. -/
theorem unbundled (a : ℝ) (ha : 1/2 < a) :
    DIRICHLET_GRH ↔
      ∀ (q : ℕ) [h : NeZero q] (χ : DirichletCharacter ℂ q) (hp : χ.IsPrimitive),
        defect ⟨q, h, χ, hp⟩ a = 0 := by
  rw [UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT a ha]
  constructor
  · intro h q inst χ hp
    exact h ⟨q, inst, χ, hp⟩
  · intro h d
    cases d with
    | mk q inst χ hp => exact @h q inst χ hp

/-- The shift a = 1 evaluates the entire completion at s = 3/2. -/
theorem three_halves :
    DIRICHLET_GRH ↔ ∀ d : PrimitiveDirichletFactor, defect d 1 = 0 :=
  UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT 1 (by norm_num)

/-- A different admissible shift for each character would also suffice. -/
theorem one_shift_each :
    DIRICHLET_GRH ↔ ∀ d : PrimitiveDirichletFactor, ∃ a : ℝ, 1/2 < a ∧ defect d a = 0 := by
  constructor
  · intro h d
    exact ⟨1, by norm_num, three_halves.mp h d⟩
  · intro h
    apply three_halves.mpr
    intro d
    obtain ⟨a, ha, he⟩ := h d
    exact (shift_iff d a 1 ha (by norm_num)).mp he

end UniversalRR

#print axioms Secondgen.Admission.OddURH.GrandReadout.Completed.rr_expansion
#print axioms Secondgen.Admission.OddURH.GrandReadout.Completed.rr_prime_eq
#print axioms UniversalRR.xi_nonzero
#print axioms UniversalRR.full_expansion
#print axioms UniversalRR.critical_summable
#print axioms UniversalRR.defect_nonneg
#print axioms UniversalRR.off_hasSum
#print axioms UniversalRR.lower_bound
#print axioms UniversalRR.character_iff
#print axioms UNIVERSAL_RIEMANN_REBIRTH_RESOLVENT
#print axioms UniversalRR.unbundled
#print axioms UniversalRR.three_halves
#print axioms UniversalRR.one_shift_each

end
