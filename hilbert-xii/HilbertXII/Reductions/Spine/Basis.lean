import HilbertXII.Dirichlet.Spine.Seeds
import HilbertXII.Dirichlet.Spine.Combine

/-! BX116. Retained basis and scaled coefficient bound for the r4 route. -/
noncomputable section
namespace HilbertXII.Reductions
open HilbertXII.Dirichlet
open scoped Classical

section Basis
variable {K E P I B : Type*} [Field K] [Field E] [Field P]
  [Algebra K E] [Algebra E P] [Algebra K P] [IsScalarTower K E P]
  [Fintype I] [Fintype B] {l : ℕ}

theorem retained_span (u : Module.Basis I E P) (c : I → Module.Basis B K E)
    (e : Fin l ≃ I × B) (a : Fin l → P)
    (ha : ∀ i j, a (e.symm (i,j)) = c i j • u i) :
    l = Fintype.card I * Fintype.card B ∧ Submodule.span K (Set.range a) = ⊤ := by
  constructor
  · simpa only [Fintype.card_fin, Fintype.card_prod] using Fintype.card_congr e
  · exact seed_span a (fun i => u i) (fun i j => c i j) u.span_eq
      (fun i => (c i).span_eq) (fun i j => ⟨e.symm (i,j), ha i j⟩)

end Basis

section TraceSum
variable {G C : Type*} [Group G] [Fintype G] [CommGroup C] [Fintype C]

theorem scaled_fiber_mode (π : G →* C) (f : G → ℂ) (χ : C →* ℂˣ)
    {r : ℕ} (hcard : Fintype.card G = r * Fintype.card C) :
    (r : ℂ) * mode χ (fun g => fiberAvg π g f) =
      ∑ σ, (χ (π σ) : ℂ) * f σ := by
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hk : (r : ℂ) * ((Fintype.card C : ℂ) * (Fintype.card G : ℂ)⁻¹) = 1 := by
    rw [← mul_assoc, ← Nat.cast_mul, ← hcard, mul_inv_cancel₀ hn]
  unfold mode fiberAvg
  rw [Finset.mul_sum]
  calc
    _ = ∑ g : C, ∑ σ : G, if π σ = g then (χ g : ℂ) * f σ else 0 := by
      refine Finset.sum_congr rfl ?_
      intro g _
      dsimp only
      rw [← mul_assoc (Fintype.card C : ℂ), mul_left_comm (r : ℂ),
        ← mul_assoc (r : ℂ), hk, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro σ _
      by_cases h : π σ = g <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      simp

end TraceSum

section Bounds
variable {G C : Type*} [Fintype G] [CommGroup C] [Fintype C]
  {l A r : ℕ} {U : Fin l → C → ℂ}

/-- For (194) take the character values times conjugates of integral roots.
The arithmetic input describes each conjugate by its bounded summands. -/
structure TraceTerms (G : Type*) [Fintype G] (A r : ℕ) (U : Fin l → C → ℂ) where
  scale : 0 < r
  parts : (C →* ℂˣ) → Fin l → G → ℂ
  formula : ∀ χ, χ ≠ 1 → ∀ i, (r : ℂ) * mode χ (U i) = ∑ g, parts χ i g
  integral : ∀ χ, χ ≠ 1 → ∀ i g, IsIntegral ℤ (parts χ i g)
  conjugates : ∀ χ, χ ≠ 1 → ∀ i (z : ℂ), minpoly ℚ z = minpoly ℚ (∑ g, parts χ i g) →
    ∃ b : G → ℂ, z = ∑ g, b g ∧ ∀ g, ‖b g‖ ≤ (A : ℝ)

/-- No exponent depending on the list length occurs in this radix. -/
theorem TraceTerms.bounds [Nonempty G] (h : TraceTerms G A r U) (ha : 0 < A) :
    DigitBounds (1 + Fintype.card G * A) r U := by
  have hp := Nat.mul_pos (Fintype.card_pos (α := G)) ha
  refine ⟨by omega, h.scale, ?_, ?_⟩
  · intro χ hn i
    rw [h.formula χ hn i]
    apply IsIntegral.sum
    intro g _
    exact h.integral χ hn i g
  · intro χ hn i
    rw [h.formula χ hn i]
    intro z hz
    obtain ⟨b, rfl, hb⟩ := h.conjugates χ hn i z hz
    calc
      ‖∑ g, b g‖ ≤ ∑ g, ‖b g‖ := norm_sum_le _ _
      _ ≤ ∑ _g : G, (A : ℝ) := Finset.sum_le_sum (fun g _ => hb g)
      _ < _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one, Nat.cast_mul]
        linarith

end Bounds
end HilbertXII.Reductions
end
