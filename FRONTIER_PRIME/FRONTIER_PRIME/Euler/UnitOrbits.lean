import FRONTIER_PRIME.Euler.GeneratorVector

/-! Dirichlet's unit theorem splits the lattice sum into a sum over nonzero
ideals and free unit translates. Torsion contributes its exact cardinality. -/
namespace FrontierPrime.Expanded.IdealOrbit
open NumberField
set_option autoImplicit false
noncomputable section

variable (K : Type) [Field K] [NumberField K]

abbrev Powers := Fin (NumberField.Units.rank K) → ℤ

def unitProduct (n : Powers K) : (𝓞 K)ˣ :=
  ∏ i, (NumberField.Units.fundSystem K i) ^ (n i)

def unitEquiv : (NumberField.Units.torsion K × Powers K) ≃ (𝓞 K)ˣ :=
  Equiv.ofBijective (fun p : NumberField.Units.torsion K × Powers K =>
    p.1.val * unitProduct K p.2) (by
    constructor
    · intro p q h
      exact (NumberField.Units.exist_unique_eq_mul_prod K
        (p.1.val * unitProduct K p.2)).unique rfl h
    · intro u
      obtain ⟨p, hp, _⟩ := NumberField.Units.exist_unique_eq_mul_prod K u
      exact ⟨p, hp.symm⟩)

def pointVector (δ : ℝ) (p : Point K) : PlaceVector K :=
  normalizedLogs (p.val.2 : K)
    (Real.exp (δ / 2) * Ideal.absNorm (inverseClassRep K p.val.1).val)

theorem pointVector_equiv (δ : ℝ) (I : Index K) (u : (𝓞 K)ˣ) :
    pointVector K δ (equiv K (I,u)) = unitPlaceVector u + generatorVector I δ := by
  unfold pointVector
  rw [equiv_apply]
  change normalizedLogs ((gen K I : K) * (u : K))
    (Real.exp (δ / 2) * Ideal.absNorm (inverseClassRep K (idealClassOfNorm K I)).val) = _
  rw [mul_comm (gen K I : K)]
  exact normalizedLogs_unit_mul u ((Subalgebra.coe_eq_zero _).not.mpr (gen_spec K I).1) _

theorem unitPlaceVector_unitEquiv (ζ : NumberField.Units.torsion K) (n : Powers K) :
    unitPlaceVector (unitEquiv K (ζ,n)) = unitPlaceVector (unitProduct K n) := by
  change unitPlaceVector (ζ.val * unitProduct K n) = _
  unfold unitPlaceVector
  apply congrArg placeVector
  funext w
  rw [NumberField.Units.coe_mul, map_mul, (NumberField.Units.mem_torsion K).mp ζ.property w,
    one_mul]

theorem class_orbit_sum (δ : ℝ) (f : PlaceVector K → ℝ)
    (hs : Summable (fun p : Point K => f (pointVector K δ p))) :
    (∑' p : Point K, f (pointVector K δ p)) =
      (NumberField.Units.torsionOrder K : ℝ) * ∑' I : Index K, ∑' n : Powers K,
        f (unitPlaceVector (unitProduct K n) + generatorVector I δ) := by
  let F (p : Point K) := f (pointVector K δ p)
  have he : Summable (F ∘ equiv K) := (equiv K).summable_iff.mpr hs
  refine ((equiv K).tsum_eq F).symm.trans (he.tsum_prod.trans ?_)
  rw [← tsum_mul_left]
  refine tsum_congr fun I => ?_
  let g (u : (𝓞 K)ˣ) := F (equiv K (I,u))
  have hg : Summable g := he.prod_factor I
  have ht : Summable (g ∘ unitEquiv K) := (unitEquiv K).summable_iff.mpr hg
  refine ((unitEquiv K).tsum_eq g).symm.trans (ht.tsum_prod.trans ?_)
  letI : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
  simp only [Function.comp_apply, g, F, pointVector_equiv, unitPlaceVector_unitEquiv]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]

end
end FrontierPrime.Expanded.IdealOrbit
