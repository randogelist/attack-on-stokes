import MMSMPhysical.TotalAction.Compact.Spine.Triads

/-! BX47. The change (x,y) ↦ (-x,x+y) exchanges the two copies of g.
Only the first factor needs a regular representative. -/
noncomputable section
open Filter MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact
namespace Frequencies
set_option backward.isDefEq.respectTransparency false

variable {X : Type} [MeasurableSpace X] [AddCommGroup X] {d : ℕ} {a : Frequencies X d}

/-- Both directions are already known to preserve the measure. This
also gives the change of variables on exceptional Fubini slices. -/
private theorem integral_via_inverse {μ : Measure X} {u v : X → X}
    (hu : MeasurePreserving u μ μ) (hv : MeasurePreserving v μ μ)
    (h₁ : ∀ x, v (u x) = x) (h₂ : ∀ x, u (v x) = x) (F : X → ℝ) :
    (∫ x, F (u x) ∂μ) = ∫ x, F x ∂μ := by
  let e : X ≃ᵐ X :=
    { toFun := u
      invFun := v
      left_inv := h₁
      right_inv := h₂
      measurable_toFun := hu.measurable
      measurable_invFun := hv.measurable }
  exact MeasurePreserving.integral_comp' (f := e) hu F

private theorem wave_inner (x : X) (v : Components d) :
    inner ℂ (a.wave x) v = ∑ j, (a.κ x j : ℂ) * v j := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro j _
  change inner ℂ (a.κ x j : ℂ) (v j) = _
  rw [RCLike.inner_apply',Complex.conj_ofReal]

private theorem reflected_wave (wave_add : ∀ x y, a.wave (x+y) = a.wave x + a.wave y)
    {u : X → Components d} (hu : a.Regular u) (x y : X) :
    inner ℂ (a.wave (x+y)) (u (-x)) = conj (inner ℂ (a.wave y) (u x)) := by
  have hr (z : X) : inner ℂ (a.wave z) (u (-x)) = conj (inner ℂ (a.wave z) (u x)) := by
    rw [wave_inner,wave_inner,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hu.real,map_mul,Complex.conj_ofReal]
  have hp : inner ℂ (a.wave x) (u x) = 0 :=
    (wave_inner (a := a) x (u x)).trans (hu.perp x)
  rw [hr,wave_add,inner_add_left,hp,zero_add]

private theorem skew_real (z w : ℂ) :
    (Complex.I * conj z * conj w).re = -(Complex.I * z * w).re := by
  have h : Complex.I * conj z * conj w = -conj (Complex.I * z * w) := by
    rw [map_mul,map_mul,Complex.conj_I,neg_mul,neg_mul,neg_neg]
  rw [h,Complex.neg_re,Complex.conj_re]

private theorem skew_at (wave_add : ∀ x y, a.wave (x+y) = a.wave x + a.wave y)
    (f g : ↥(a.core)) {u : X → Components d} (hu : a.Regular u) (x : X)
    (hx : f.val x = u x) (hnx : f.val (-x) = u (-x)) (y : X) :
    a.triad f g g (-x,x+y) = -a.triad f g g (x,y) := by
  have hswap : inner ℂ (g.val y) (g.val (x+y)) =
      conj (inner ℂ (g.val (x+y)) (g.val y)) :=
    (inner_conj_symm (𝕜 := ℂ) (g.val y) (g.val (x+y))).symm
  have hsum : -x + (x+y) = y := by rw [← add_assoc,neg_add_cancel,zero_add]
  change (Complex.I * inner ℂ (a.wave (x+y)) (f.val (-x)) *
    inner ℂ (g.val (-x + (x+y))) (g.val (x+y))).re =
    -(Complex.I * inner ℂ (a.wave y) (f.val x) *
      inner ℂ (g.val (x+y)) (g.val y)).re
  rw [hsum,hnx,hx,reflected_wave wave_add hu x y,hswap]
  exact skew_real _ _

variable [SFinite a.σ] {B : ↥(a.core) →ₗ[ℝ] ↥(a.core) →ₗ[ℝ] ↥(a.core)}

theorem Grid.cancel (p : a.Grid)
    (neg : MeasurePreserving (fun x : X => -x) a.σ a.σ)
    (wave_add : ∀ x y, a.wave (x+y) = a.wave x + a.wave y)
    (law : a.TransportLaw B) (f g : ↥(a.core)) : ⟪g,B f g⟫ = 0 := by
  rw [law f g g]
  by_cases hi : Integrable (a.triad f g g) (a.σ.prod a.σ)
  · rw [integral_prod _ hi]
    let F (x : X) := ∫ y, a.triad f g g (x,y) ∂a.σ
    change (∫ x, F x ∂a.σ) = 0
    obtain ⟨u,he,hu⟩ := f.property
    have hrep : ∀ᵐ x ∂a.σ, f.val x = u x := he
    have hflip : ∀ᵐ x ∂a.σ, F (-x) = -F x := by
      filter_upwards [hrep,neg.quasiMeasurePreserving.ae hrep] with x hx hnx
      calc
        F (-x) = ∫ y, a.triad f g g (-x,x+y) ∂a.σ :=
          (integral_via_inverse (p.translate x) (p.translate (-x))
            (by intro y; simp) (by intro y; simp) (fun y => a.triad f g g (-x,y))).symm
        _ = ∫ y, -a.triad f g g (x,y) ∂a.σ :=
          integral_congr_ae (Eventually.of_forall (skew_at wave_add f g hu x hx hnx))
        _ = -F x := integral_neg (fun y => a.triad f g g (x,y))
    have h : (∫ x, F x ∂a.σ) = -(∫ x, F x ∂a.σ) := by
      calc
        _ = ∫ x, F (-x) ∂a.σ := (integral_via_inverse neg neg neg_neg neg_neg F).symm
        _ = ∫ x, -F x ∂a.σ := integral_congr_ae hflip
        _ = _ := integral_neg F
    linarith
  · exact integral_undef hi

end Frequencies
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
