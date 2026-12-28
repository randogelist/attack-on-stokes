import Mathlib

/-! Character sums and the normality criterion in BX107. -/

noncomputable section
namespace HilbertXII.Dirichlet

open scoped IsMulCommutative

section Characters
variable {G : Type*} [CommGroup G] [Fintype G]

def mode (χ : G →* ℂˣ) (v : G → ℂ) : ℂ :=
  ∑ g, (χ g : ℂ) * v g

theorem mode_one (v : G → ℂ) : mode 1 v = ∑ g, v g := by
  simp [mode]

theorem mode_const {χ : G →* ℂˣ} (χne : χ ≠ 1) (c : ℂ) :
    mode χ (fun _ => c) = 0 := by
  have hex : ∃ t, χ t ≠ 1 := by
    by_contra! h
    exact χne (MonoidHom.ext h)
  obtain ⟨t, ht⟩ := hex
  have hχ : (χ t : ℂ) ≠ 1 := fun e => ht (Units.ext e)
  have he : (χ t : ℂ) * mode χ (fun _ => c) = mode χ (fun _ => c) := by
    unfold mode
    rw [Finset.mul_sum]
    calc
      _ = ∑ g : G, (χ (t * g) : ℂ) * c := by
          simp only [map_mul, Units.val_mul, mul_assoc]
      _ = _ := Equiv.sum_comp (Equiv.mulLeft t) (fun u => (χ u : ℂ) * c)
  exact (mul_eq_zero.mp (show ((χ t : ℂ) - 1) * mode χ (fun _ => c) = 0 by
    rw [sub_mul, one_mul, he, sub_self])).resolve_left (sub_ne_zero.mpr hχ)
private def evalInv (t : G) : (G →* ℂˣ) →* ℂ where
  toFun χ := (χ (t⁻¹) : ℂ)
  map_one' := rfl
  map_mul' _ _ := rfl

private theorem evalInv_injective : Function.Injective (evalInv (G := G)) := by
  intro t u he
  apply inv_injective
  apply (CommGroup.forall_apply_eq_apply_iff G (M := ℂ)).mp
  intro χ
  exact Units.ext (DFunLike.congr_fun he χ)

/-- Fourier diagonalization of translates. -/
theorem translates_independent (v : G → ℂ) (hv : ∀ χ, mode χ v ≠ 0)
    (f : G → ℂ) (hf : ∀ t, (∑ g, f g * v (t * g)) = 0) : ∀ i, f i = 0 := by
  have hsum (χ : G →* ℂˣ) : (∑ g, f g * (χ (g⁻¹) : ℂ)) = 0 := by
    suffices h : (∑ g, f g * (χ (g⁻¹) : ℂ)) * mode χ v = 0 from
      (mul_eq_zero.mp h).resolve_right (hv χ)
    calc
      _ = ∑ g, ∑ t, (χ t : ℂ) * (f g * v (t * g)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro g _
        have hr : mode χ v = ∑ t, (χ (t * g) : ℂ) * v (t * g) :=
          (Equiv.sum_comp (Equiv.mulRight g) (fun t => (χ t : ℂ) * v t)).symm
        rw [hr, Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro t _
        have hh : (χ (g⁻¹) : ℂ) * (χ (t * g) : ℂ) = (χ t : ℂ) := by
          rw [← Units.val_mul, ← map_mul, mul_comm t g, inv_mul_cancel_left]
        rw [← mul_assoc, mul_assoc (f g), hh]
        ring
      _ = 0 := by
        rw [Finset.sum_comm]
        simp only [← Finset.mul_sum, hf, mul_zero, Finset.sum_const_zero]
  have hi := (linearIndependent_monoidHom (G →* ℂˣ) ℂ).comp evalInv
    (evalInv_injective (G := G))
  apply Fintype.linearIndependent_iff.mp hi f
  funext χ
  rw [Finset.sum_apply]
  exact hsum χ

end Characters

section Galois

variable {K H : Type*} [Field K] [Field H] [Algebra K H]
  [FiniteDimensional K H] [IsAbelianGalois K H]

def orbit (K : Type*) [Field K] [Algebra K H] (ι : H →+* ℂ) (x : H)
    (g : H ≃ₐ[K] H) : ℂ := ι (g x)

variable (ι : H →+* ℂ)
/-- A spanning list cannot be invisible to any character. -/
theorem detects_each_mode {J : Type*} (x : J → H)
    (hx : Submodule.span K (Set.range x) = ⊤)
    (χ : (H ≃ₐ[K] H) →* ℂˣ) : ∃ j, mode χ (orbit K ι (x j)) ≠ 0 := by
  by_contra! hn
  have hzero (z : H) : mode χ (orbit K ι z) = 0 := by
    have hz : z ∈ Submodule.span K (Set.range x) := by rw [hx]; trivial
    induction hz using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact hn j
    | zero => simp [mode, orbit]
    | add a b _ _ ha hb =>
        simp only [mode, orbit, map_add, mul_add, Finset.sum_add_distrib] at ha hb ⊢
        rw [ha, hb, add_zero]
    | smul c a _ ha =>
        have he : mode χ (orbit K ι (c • a)) =
            ι (algebraMap K H c) * mode χ (orbit K ι a) := by
          unfold mode orbit
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro g _
          rw [Algebra.smul_def, map_mul g, g.commutes, map_mul ι, mul_left_comm]
        rw [he, ha, mul_zero]
  let e : (H ≃ₐ[K] H) → H →* ℂ := fun g =>
    { toFun := fun a => ι (g a)
      map_one' := by rw [map_one, map_one]
      map_mul' := fun a b => by rw [map_mul, map_mul] }
  have he : Function.Injective e := by
    intro g k h
    apply AlgEquiv.ext
    intro a
    exact ι.injective (DFunLike.congr_fun h a)
  have hi := (linearIndependent_monoidHom H ℂ).comp e he
  have hs : (∑ g, (χ g : ℂ) • (⇑(e g) : H → ℂ)) = 0 := by
    funext a
    rw [Finset.sum_apply]
    exact hzero a
  exact (χ 1).ne_zero (Fintype.linearIndependent_iff.mp hi (fun g => (χ g : ℂ)) hs 1)

/-- Full support implies independence over the base field. -/
theorem normal_of_modes (x : H)
    (hm : ∀ χ, mode χ (orbit K ι x) ≠ 0) :
    LinearIndependent K (fun g : H ≃ₐ[K] H => g x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f hf i
  let c : (H ≃ₐ[K] H) → ℂ := fun g => ι (algebraMap K H (f g))
  have hs (t : H ≃ₐ[K] H) : (∑ g, c g * orbit K ι x (t * g)) = 0 := by
    calc
      _ = ι (t (∑ g, f g • g x)) := by
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl ?_
        intro g _
        rw [Algebra.smul_def, map_mul t, t.commutes, map_mul ι]
        <;> rfl
      _ = 0 := by rw [hf, map_zero, map_zero]
  have h := translates_independent _ hm c hs i
  exact (algebraMap K H).injective (ι.injective (h.trans
    (show ι (algebraMap K H 0) = 0 by rw [map_zero, map_zero]).symm))

end Galois
end HilbertXII.Dirichlet
end
