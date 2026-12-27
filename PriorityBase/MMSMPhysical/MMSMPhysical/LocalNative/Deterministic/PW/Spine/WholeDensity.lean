import MMSMPhysical.LocalNative.Deterministic.main
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set Filter FourierTransform
open scoped ENNReal Interval ContDiff Topology InnerProductSpace FourierTransform
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 3500

namespace MMSMPhysical.LocalNative.Deterministic.PW
variable {d : ℕ} {ν H R : ℝ} {a : Euclidean.Datum d}
  {u : Euclidean.Velocity d} {p : Euclidean.Pressure d}
local notation "X" => Euclidean.Space d
local notation "V" => PhysicalL2 d

namespace CompactTests

private theorem d_smooth {φ : Euclidean.Field d} (h : ContDiff ℝ ∞ φ) (i : Fin d) :
    ContDiff ℝ ∞ (Euclidean.spatialDerivative φ i) :=
  (h.fderiv_right (by simp)).clm_apply contDiff_const

private theorem lap_add {φ ψ : Euclidean.Field d} (h : ContDiff ℝ ∞ φ)
    (k : ContDiff ℝ ∞ ψ) :
    Euclidean.laplacian (φ + ψ) = Euclidean.laplacian φ + Euclidean.laplacian ψ := by
  have he (i : Fin d) : Euclidean.spatialDerivative (φ + ψ) i =
      Euclidean.spatialDerivative φ i + Euclidean.spatialDerivative ψ i := by
    funext x
    unfold Euclidean.spatialDerivative
    rw [fderiv_add (h.differentiable (by simp) x) (k.differentiable (by simp) x)] <;> rfl
  funext x
  simp only [Euclidean.laplacian, Pi.add_apply, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [he i, fderiv_add ((d_smooth h i).differentiable (by simp) x)
    ((d_smooth k i).differentiable (by simp) x)] <;> rfl

private theorem lap_smul {φ : Euclidean.Field d} (h : ContDiff ℝ ∞ φ) (c : ℝ) :
    Euclidean.laplacian (c • φ) = c • Euclidean.laplacian φ := by
  have he (i : Fin d) : Euclidean.spatialDerivative (c • φ) i =
      c • Euclidean.spatialDerivative φ i := by
    funext x
    unfold Euclidean.spatialDerivative
    rw [fderiv_const_smul (h.differentiable (by simp) x) c] <;> rfl
  funext x
  simp only [Euclidean.laplacian, Pi.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he i, fderiv_const_smul ((d_smooth h i).differentiable (by simp) x) c] <;> rfl

/-- Exact range, so no closure of a larger span is substituted for density. -/
def lapRange (d : ℕ) : Submodule ℝ (PhysicalL2 d) where
  carrier := laplaceTests d
  zero_mem' := by
    have h₀ : ContDiff ℝ ∞ (0 : Euclidean.Field d) := contDiff_const
    have hz : Euclidean.laplacian (0 : Euclidean.Field d) = 0 := by
      simpa only [zero_smul] using lap_smul h₀ 0
    refine ⟨0, h₀, HasCompactSupport.zero, ?_, ?_, ?_⟩
    · rw [hz]; exact continuous_const
    · rw [hz]; exact HasCompactSupport.zero
    · rw [hz]
      exact Lp.coeFn_zero (E := Euclidean.Space d) (p := 2)
        (μ := (volume : Measure (Euclidean.Space d)))
  add_mem' := by
    rintro z w ⟨φ,hφ,kφ,cφ,lφ,hz⟩ ⟨ψ,hψ,kψ,cψ,lψ,hw⟩
    refine ⟨φ+ψ,hφ.add hψ,kφ.add kψ,?_,?_,?_⟩ <;> rw [lap_add hφ hψ]
    · exact cφ.add cψ
    · exact lφ.add lψ
    · filter_upwards [Lp.coeFn_add z w,hz,hw] with x hx hy ht
      simp only [hx,Pi.add_apply,hy,ht]
  smul_mem' := by
    rintro c z ⟨φ,hφ,kφ,cφ,lφ,hz⟩
    refine ⟨c • φ,contDiff_const.smul hφ,?_,?_,?_,?_⟩
    · exact kφ.comp_left (g := fun x : Euclidean.Space d => c • x) (smul_zero c)
    · rw [lap_smul hφ c]; exact cφ.const_smul c
    · rw [lap_smul hφ c]; exact lφ.comp_left (g := fun x : Euclidean.Space d => c • x) (smul_zero c)
    · rw [lap_smul hφ c]
      filter_upwards [Lp.coeFn_smul c z,hz] with x hx hy
      simp only [hx,Pi.smul_apply,hy]

def scalarLap (φ : X → ℝ) (x : X) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y => fderiv ℝ φ y (Euclidean.basis i)) x (Euclidean.basis i)

/-- Scalar weak Liouville property supplied by PW.scalarLiouville in the next layer. -/
def ScalarLiouville (d : ℕ) : Prop :=
  ∀ f : Euclidean.Space d → ℝ, MemLp f 2 volume →
    (∀ φ : Euclidean.Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Continuous (scalarLap φ) → HasCompactSupport (scalarLap φ) →
      (∫ x, scalarLap φ x * f x) = 0) → ∀ᵐ x ∂volume, f x = 0

private theorem lap_comp (L : ℝ →L[ℝ] X) {φ : X → ℝ} (h : ContDiff ℝ ∞ φ) :
    Euclidean.laplacian (L ∘ φ) = L ∘ scalarLap φ := by
  let D (i : Fin d) (y : X) := fderiv ℝ φ y (Euclidean.basis i)
  have he (i : Fin d) : Euclidean.spatialDerivative (L ∘ φ) i = L ∘ D i := by
    funext x
    exact congrArg (fun A : X →L[ℝ] X => A (Euclidean.basis i))
      (L.hasFDerivAt.comp x (h.differentiable (by simp) x).hasFDerivAt).fderiv
  funext x
  change (∑ i, fderiv ℝ (Euclidean.spatialDerivative (L ∘ φ) i) x (Euclidean.basis i)) =
    L (∑ i, fderiv ℝ (D i) x (Euclidean.basis i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he]
  have hi : ContDiff ℝ ∞ (D i) := (h.fderiv_right (by simp)).clm_apply contDiff_const
  exact congrArg (fun A : X →L[ℝ] X => A (Euclidean.basis i))
    (L.hasFDerivAt.comp x (hi.differentiable (by simp) x).hasFDerivAt).fderiv

theorem dense (h : ScalarLiouville d) : Dense (laplaceTests d) := by
  let K := lapRange d
  have ho : Kᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro g hg
    have hs (i : Fin d) : ∀ᵐ x ∂volume, g x i = 0 := by
      let F : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i
      apply h (fun x => g x i) ((Lp.memLp g).continuousLinearMap_comp F)
      intro φ hφ kφ cφ lφ
      let L : ℝ →L[ℝ] X := (ContinuousLinearMap.id ℝ ℝ).smulRight (Euclidean.basis i)
      have hc : Continuous (L ∘ scalarLap φ) := L.continuous.comp cφ
      have hk : HasCompactSupport (L ∘ scalarLap φ) := lφ.comp_left (map_zero L)
      have hm : MemLp (L ∘ scalarLap φ) 2 volume := hc.memLp_of_hasCompactSupport hk
      let z := hm.toLp (L ∘ scalarLap φ)
      have hz : z ∈ K := by
        refine ⟨L ∘ φ, L.contDiff.comp hφ,kφ.comp_left (map_zero L),?_,?_,?_⟩ <;>
          rw [lap_comp L hφ]
        · exact hc
        · exact hk
        · exact hm.coeFn_toLp
      have he := (K.mem_orthogonal g).mp hg z hz
      rw [L2.inner_def] at he
      refine Eq.trans (integral_congr_ae ?_) he
      filter_upwards [hm.coeFn_toLp] with x hx
      change scalarLap φ x * g x i = ⟪z x,g x⟫_ℝ
      change z x = scalarLap φ x • Euclidean.basis i at hx
      rw [hx,real_inner_smul_left]
      simp [PiLp.inner_apply, RCLike.inner_apply, Euclidean.basis]
    change g = 0
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [ae_all_iff.mpr hs] with x hx
    change g x = 0
    exact PiLp.ext hx
  have hk := K.topologicalClosure_eq_top_iff.mpr ho
  intro z
  change z ∈ K.topologicalClosure
  rw [hk]
  exact Submodule.mem_top

end CompactTests
end MMSMPhysical.LocalNative.Deterministic.PW
end
