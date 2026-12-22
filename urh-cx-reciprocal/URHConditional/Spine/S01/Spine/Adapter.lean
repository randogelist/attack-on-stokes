import URHConditional.Spine.S01.main
import URHConditional.Spine.Registry

/-! Compare the Euler and primitive character arithmetic rows. -/
set_option autoImplicit false
noncomputable section
namespace URHConditional.S01Core.Full.Cross

def adapt (E : Registry.Euler) : LocalFactors where
  roots q := if q.Prime then List.ofFn (E.root q) else []
  poleOrder := E.pole
  degreeBound := E.degree
  conductor := E.conductor
  archBound := E.pole + ∑ i : Fin E.degree, ⌈Real.log (2 + ‖E.shifts i‖)⌉₊

theorem adapt_coeff (E : Registry.Euler) :
    (adapt E).profile.coeff = E.row.coeff := by
  funext a
  simp only [LocalFactors.profile, LocalFactors.coefficient, Registry.Euler.row]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q.Prime
  · simp only [adapt, if_pos h, List.map_ofFn, Fin.sum_ofFn, Function.comp_apply,
      Complex.re_sum]
  · simp [adapt, h]

theorem adapt_pole (E : Registry.Euler) :
    (adapt E).profile.pole = E.row.pole := rfl

private theorem log_ceil_le_self (q : ℕ) : ⌈Real.log (q : ℝ)⌉₊ ≤ q :=
  Nat.ceil_le.mpr (Real.log_le_self (Nat.cast_nonneg q))

theorem adapt_bias (E : Registry.Euler) :
    E.row.bias ≤ (adapt E).profile.bias := by
  let t := ∑ i : Fin E.degree, ⌈Real.log (2 + ‖E.shifts i‖)⌉₊
  change 12 * (1 + E.degree + E.pole + ⌈Real.log (E.conductor : ℝ)⌉₊ + t) ≤
    32 * (E.degree + E.conductor + (E.pole + t) + 1)
  have hc := log_ceil_le_self E.conductor
  omega

def adaptProvider {F : TheEndOfRH.RHFamilyData} (P : Registry.Providers F) :
    Providers F where
  grand x := adapt (P.grand x)
  generalHecke x := adapt (P.hecke x)
  finiteHecke x := adapt (P.finiteHecke x)
  motivic x := adapt (P.motivic x)

theorem character_coeff (D : TheEndOfRH.PrimitiveDirichletFactor) :
    (character D).coeff = (Registry.dirichlet D).coeff := rfl

theorem character_pole (D : TheEndOfRH.PrimitiveDirichletFactor) :
    (character D).pole = (Registry.dirichlet D).pole := rfl

theorem character_bias (D : TheEndOfRH.PrimitiveDirichletFactor) :
    (Registry.dirichlet D).bias ≤ (character D).bias := by
  change 12 * (5 + ⌈Real.log (D.modulus : ℝ)⌉₊) ≤ 32 * (D.modulus + 2)
  have hm := log_ceil_le_self D.modulus
  omega

end URHConditional.S01Core.Full.Cross
end

#print axioms URHConditional.S01Core.Full.Cross.adapt_coeff
#print axioms URHConditional.S01Core.Full.Cross.adapt_pole
#print axioms URHConditional.S01Core.Full.Cross.adapt_bias
#print axioms URHConditional.S01Core.Full.Cross.character_bias
