import HilbertXII.Dirichlet.Spine.Frobenius
import HilbertXII.Dirichlet.Spine.Projection

/-! BX103–105. The quotient is abelian, the averaging group need not be. -/
noncomputable section
namespace HilbertXII.Dirichlet
open scoped Classical

variable {G C : Type*} [Group G] [Fintype G] [CommGroup C]

def avg (u : G → ℂ) : ℂ := (Fintype.card G : ℂ)⁻¹ * ∑ σ, u σ

def central (u : G → ℂ) (σ : G) : ℂ := avg (fun τ => u (τ * σ * τ⁻¹))

def selectedClass (π : G →* C) (g : C) (u : G → ℂ) (σ : G) : ℂ :=
  if π σ = g then central u σ else 0

def ClassInvariant (u : G → ℂ) : Prop := ∀ τ σ, u (τ * σ * τ⁻¹) = u σ

theorem central_invariant (u : G → ℂ) : ClassInvariant (central u) := by
  intro t σ
  unfold central avg
  congr 1
  calc
    _ = ∑ τ, u ((τ * t) * σ * (τ * t)⁻¹) := by simp only [mul_inv_rev, mul_assoc]
    _ = _ := Equiv.sum_comp (Equiv.mulRight t) (fun τ => u (τ * σ * τ⁻¹))

theorem project_conj (π : G →* C) (τ σ : G) : π (τ * σ * τ⁻¹) = π σ := by
  rw [map_mul, map_mul, map_inv, mul_comm (π τ), mul_assoc, mul_inv_cancel, mul_one]

theorem selected_invariant (π : G →* C) (g : C) (u : G → ℂ) :
    ClassInvariant (selectedClass π g u) := by
  intro τ σ
  unfold selectedClass
  rw [project_conj, central_invariant u τ σ]

theorem selected_average [Fintype C] (π : G →* C) (g : C) (u : G → ℂ) :
    (Fintype.card C : ℂ) * avg (selectedClass π g u) = fiberAvg π g u := by
  let v : G → ℂ := fun σ => if π σ = g then u σ else 0
  have he (σ : G) : selectedClass π g u σ = central v σ := by
    by_cases h : π σ = g <;> simp [selectedClass, central, avg, v, project_conj, h]
  have hr (τ : G) : ∑ σ, v (τ * σ * τ⁻¹) = ∑ σ, v σ :=
    Equiv.sum_comp (MulAut.conj τ).toEquiv v
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : ∑ σ, selectedClass π g u σ = ∑ σ, v σ := by
    simp only [he, central, avg]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [hr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  unfold avg fiberAvg
  rw [hsum]
  <;> rfl

theorem embedded_local_mean {K P W J : Type*} [Field K] [Field P] [Algebra K P]
    [FiniteDimensional K P] [IsGalois K P] [CharZero P] [Fintype W] [Fintype J]
    [Nonempty W] [Nonempty J] {E : IntermediateField K P} {σ : P ≃ₐ[K] P}
    {y : P} {n r : ℕ} (ι : P →+* ℂ) (D : FrobeniusData K P W J E σ y n r) :
    ι D.coefficient * (ι y) ^ r = central (fun τ => ι (τ y)) σ := by
  simpa only [central, avg, map_mul, map_sum, map_natCast, map_inv₀, map_pow] using
    congrArg ι D.conjugacy_mean

end HilbertXII.Dirichlet
end
