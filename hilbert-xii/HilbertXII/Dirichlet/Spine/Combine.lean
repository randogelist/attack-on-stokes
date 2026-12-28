import HilbertXII.Dirichlet.Spine.Modes
import HilbertXII.Dirichlet.Spine.Height

/-! Equations (178) and (179). The combining rule only sees the ordered inputs. -/
noncomputable section
namespace HilbertXII.Dirichlet
open scoped IsMulCommutative

variable {l : ℕ}

def weightBase (d n l A : ℕ) := 1 + d * n ^ l * A

def assemble {G R : Type*} [Fintype G] [Field R] (M : ℕ)
    (U : Fin l → G → R) (g : G) : R :=
  (Fintype.card G : R)⁻¹ + ∑ j : Fin l, ((M : R) ^ (j.val + 1))⁻¹ *
    (U j g - (Fintype.card G : R)⁻¹ * ∑ t, U j t)

section Finite
variable {G : Type*} [Fintype G]

theorem assemble_sum [Nonempty G] (M : ℕ) (U : Fin l → G → ℂ) :
    ∑ g, assemble M U g = 1 := by
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h (j : Fin l) :
      ∑ g, ((M : ℂ) ^ (j.val + 1))⁻¹ *
        (U j g - (Fintype.card G : ℂ)⁻¹ * ∑ t, U j t) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul,
      sub_self, mul_zero]
  unfold assemble
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ hc, Finset.sum_comm]
  simp only [h, Finset.sum_const_zero, add_zero]

variable [CommGroup G]

theorem mode_assemble (M : ℕ) (U : Fin l → G → ℂ) {χ : G →* ℂˣ} (hne : χ ≠ 1) :
    mode χ (assemble M U) =
      ∑ j, ((M : ℂ) ^ (j.val + 1))⁻¹ * mode χ (U j) := by
  have hz (c : ℂ) : ∑ g, (χ g : ℂ) * c = 0 := mode_const hne c
  let d : Fin l → ℂ := fun j => ((M : ℂ) ^ (j.val + 1))⁻¹
  let c : Fin l → ℂ := fun j => (Fintype.card G : ℂ)⁻¹ * ∑ t, U j t
  change (∑ g, (χ g : ℂ) * ((Fintype.card G : ℂ)⁻¹ +
    ∑ j, d j * (U j g - c j))) = ∑ j, d j * mode χ (U j)
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [hz, zero_add, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  calc
    _ = d j * ∑ g, (χ g : ℂ) * (U j g - c j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ = d j * mode χ (U j) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hz, sub_zero, mode]

/-- Integrality and strict conjugate bounds alone. Nonvanishing is derived. -/
structure DigitBounds (M D : ℕ) (U : Fin l → G → ℂ) : Prop where
  base : 2 ≤ M
  scale : 0 < D
  integral : ∀ (χ : G →* ℂˣ), χ ≠ 1 → ∀ j, IsIntegral ℤ ((D : ℂ) * mode χ (U j))
  small : ∀ (χ : G →* ℂˣ), χ ≠ 1 → ∀ j, ConjugateBound M ((D : ℂ) * mode χ (U j))

theorem all_modes {M D : ℕ} {U : Fin l → G → ℂ} (h : DigitBounds M D U)
    (hs : ∀ χ, ∃ j, mode χ (U j) ≠ 0) (χ : G →* ℂˣ) :
    mode χ (assemble M U) ≠ 0 := by
  by_cases he : χ = 1
  · rw [he, mode_one, assemble_sum]
    exact one_ne_zero
  obtain ⟨j, hj⟩ := hs χ
  have hd : (D : ℂ) ≠ 0 := by exact_mod_cast h.scale.ne'
  have hn := weighted_sum_ne_zero (fun k => (D : ℂ) * mode χ (U k)) h.base
    (h.integral χ he) (h.small χ he) ⟨j, mul_ne_zero hd hj⟩
  intro hz
  apply hn
  calc
    _ = (D : ℂ) * mode χ (assemble M U) := by
      rw [mode_assemble M U he, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ = 0 := by rw [hz, mul_zero]

end Finite

section Field
variable {K H : Type*} [Field K] [Field H] [Algebra K H]
  [FiniteDimensional K H] [IsAbelianGalois K H]

def generator (K : Type*) [Field K] [Algebra K H] [FiniteDimensional K H]
    (M : ℕ) (x : Fin l → H) : H :=
  assemble M (fun j (g : H ≃ₐ[K] H) => g (x j)) 1

theorem generator_orbit (ι : H →+* ℂ) (M : ℕ) (x : Fin l → H) :
    orbit K ι (generator K M x) = assemble M (fun j => orbit K ι (x j)) := by
  funext g
  have hp (j : Fin l) : (∑ t : H ≃ₐ[K] H, g (t (x j))) = ∑ t : H ≃ₐ[K] H, t (x j) :=
    Equiv.sum_comp (Equiv.mulLeft g) (fun u : H ≃ₐ[K] H => u (x j))
  simp only [orbit, generator, assemble, AlgEquiv.one_apply, map_add, map_sub, map_mul,
    map_sum, map_inv₀, map_pow, map_natCast, hp]

theorem trace_generator (ι : H →+* ℂ) (M : ℕ) (x : Fin l → H) :
    Algebra.trace K H (generator K M x) = 1 := by
  apply (algebraMap K H).injective
  apply ι.injective
  rw [trace_eq_sum_automorphisms, map_sum, map_one, map_one]
  change ∑ g, orbit K ι (generator K M x) g = 1
  rw [generator_orbit, assemble_sum]

theorem generator_independent {M D : ℕ} (ι : H →+* ℂ) (x : Fin l → H)
    (hs : Submodule.span K (Set.range x) = ⊤)
    (hb : DigitBounds M D (fun j => orbit K ι (x j))) :
    LinearIndependent K (fun g : H ≃ₐ[K] H => g (generator K M x)) := by
  apply normal_of_modes ι
  rw [generator_orbit]
  exact all_modes hb (detects_each_mode ι x hs)

end Field
end HilbertXII.Dirichlet
end
