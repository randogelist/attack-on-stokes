import MMSMPhysical.LocalNative.Deterministic.main
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
W03. For every smooth scalar f the gradient pairs against Δφ just
as it does against ∇div φ. All integrations by parts have a compact
factor, so no decay condition is placed on f or on its derivatives.
-/
noncomputable section
open BTierLeanTreeMirror ModifiedNSE MeasureTheory Set Filter
open scoped ENNReal Interval ContDiff Topology InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.LocalNative.Deterministic.PW
variable {d : ℕ}
local notation "X" => Euclidean.Space d

def GradientTest (d : ℕ) : Prop :=
  ∀ φ : Euclidean.Field d, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∃ χ : Euclidean.Space d → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      Continuous (Euclidean.gradient χ) ∧ HasCompactSupport (Euclidean.gradient χ) ∧
      ∀ p q : Euclidean.Space d → ℝ, ContDiff ℝ ∞ p → ContDiff ℝ ∞ q →
        (∫ x, ⟪Euclidean.gradient p x - Euclidean.gradient q x, Euclidean.laplacian φ x⟫_ℝ) =
          ∫ x, ⟪Euclidean.gradient p x - Euclidean.gradient q x, Euclidean.gradient χ x⟫_ℝ

namespace Green

def D (i : Fin d) (f : X → ℝ) (x : X) : ℝ := fderiv ℝ f x (Euclidean.basis i)

theorem smooth {f : X → ℝ} (h : ContDiff ℝ ∞ f) (i : Fin d) :
    ContDiff ℝ ∞ (D i f) := (h.fderiv_right (by simp)).clm_apply contDiff_const

theorem compact {f : X → ℝ} (k : HasCompactSupport f) (i : Fin d) :
    HasCompactSupport (D i f) := by
  apply HasCompactSupport.of_support_subset_isCompact k
  intro x hx
  by_contra hn
  have sub : tsupport (D i f) ⊆ tsupport f :=
    tsupport_fderiv_apply_subset ℝ (Euclidean.basis i)
  have ho : x ∉ tsupport (D i f) := fun h => hn (sub h)
  exact hx (image_eq_zero_of_notMem_tsupport ho)

theorem commute {f : X → ℝ} (h : ContDiff ℝ ∞ f) (i j : Fin d) :
    D i (D j f) = D j (D i f) := by
  funext x
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := h.fderiv_right (by simp)
  have he (a b : Fin d) :
      D a (D b f) x = fderiv ℝ (fderiv ℝ f) x (Euclidean.basis a) (Euclidean.basis b) := by
    let L := ContinuousLinearMap.apply ℝ ℝ (Euclidean.basis b)
    exact congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis a))
      (L.hasFDerivAt.comp x (hd.differentiable (by simp) x).hasFDerivAt).fderiv
  rw [he, he]
  have h₂ : ContDiff ℝ 2 f := by
    simpa only [Nat.cast_ofNat] using contDiff_infty.mp h 2
  have hs : IsSymmSndFDerivAt ℝ f x := h₂.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hs (Euclidean.basis i) (Euclidean.basis j)

theorem prod_int {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (kg : HasCompactSupport g) : Integrable (fun x => f x * g x) volume := by
  apply (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact kg
  intro x hx
  by_contra hn
  exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])

theorem parts {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (kg : HasCompactSupport g) (i : Fin d) :
    (∫ x, f x * D i g x) = -(∫ x, D i f x * g x) :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := f) (g := g) (v := Euclidean.basis i)
    (prod_int (smooth hf i) hg kg) (prod_int hf (smooth hg i) (compact kg i))
    (prod_int hf hg kg) (fun x _ => hf.differentiable (by simp) x)
    (fun x _ => hg.differentiable (by simp) x)

/-- Move the two derivatives in direction j to f. Commuting i
past j twice permits the last transfer back to the compact field. -/
theorem transfer {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (kg : HasCompactSupport g) (i j : Fin d) :
    (∫ x, D i f x * D j (D j g) x) = -(∫ x, D j (D j f) x * D i g x) := by
  rw [parts (smooth hf i) (smooth hg j) (compact kg j) j,
    parts (smooth (smooth hf i) j) hg kg j, neg_neg,
    commute hf j i, commute (smooth hf j) j i,
    parts (smooth (smooth hf j) j) hg kg i, neg_neg]

def coord (i : Fin d) : X →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin d => ℝ) i

theorem component {φ : Euclidean.Field d} (h : ContDiff ℝ ∞ φ) (i j : Fin d) :
    D j (coord i ∘ φ) = coord i ∘ Euclidean.spatialDerivative φ j := by
  funext x
  exact congrArg (fun A : X →L[ℝ] ℝ => A (Euclidean.basis j))
    ((coord i).hasFDerivAt.comp x (h.differentiable (by simp) x).hasFDerivAt).fderiv

theorem sum_inner (f : X → ℝ) (v : X) (x : X) :
    ⟪Euclidean.gradient f x,v⟫_ℝ = ∑ i, D i f x * coord i v := by
  change ⟪Euclidean.gradient f x,v⟫_ℝ = ∑ i : Fin d, Euclidean.gradient f x i * v i
  simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]

theorem identity {φ : Euclidean.Field d} (hφ : ContDiff ℝ ∞ φ) (kφ : HasCompactSupport φ)
    {f : X → ℝ} (hf : ContDiff ℝ ∞ f)
    (hχ : ContDiff ℝ ∞ (Euclidean.divergence φ)) (kχ : HasCompactSupport (Euclidean.divergence φ)) :
    (∫ x, ⟪Euclidean.gradient f x, Euclidean.laplacian φ x⟫_ℝ) =
      ∫ x, ⟪Euclidean.gradient f x, Euclidean.gradient (Euclidean.divergence φ) x⟫_ℝ := by
  let g (i : Fin d) := coord i ∘ φ
  have hg (i : Fin d) : ContDiff ℝ ∞ (g i) := (coord i).contDiff.comp hφ
  have kg (i : Fin d) : HasCompactSupport (g i) := kφ.comp_left (map_zero (coord i))
  have hs (j : Fin d) : ContDiff ℝ ∞ (Euclidean.spatialDerivative φ j) :=
    (hφ.fderiv_right (by simp)).clm_apply contDiff_const
  have e (x : X) : ⟪Euclidean.gradient f x,Euclidean.laplacian φ x⟫_ℝ =
      ∑ j : Fin d, ∑ i : Fin d, D i f x * D j (D j (g i)) x := by
    change ⟪Euclidean.gradient f x,∑ j : Fin d,
      Euclidean.spatialDerivative (Euclidean.spatialDerivative φ j) j x⟫_ℝ = _
    rw [inner_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [g]
    rw [component hφ, component (hs j)] <;> rfl
  have e' (x : X) : ⟪Euclidean.gradient f x,Euclidean.gradient (Euclidean.divergence φ) x⟫_ℝ =
      ∑ j : Fin d, D j f x * D j (Euclidean.divergence φ) x :=
    sum_inner f _ x
  have hi (j i : Fin d) : Integrable (fun x => D i f x * D j (D j (g i)) x) volume :=
    prod_int (smooth hf i) (smooth (smooth (hg i) j) j) (compact (compact (kg i) j) j)
  simp_rw [e, e']
  rw [integral_finsetSum Finset.univ (fun j _ => integrable_finsetSum Finset.univ (fun i _ => hi j i)),
    integral_finsetSum Finset.univ (fun j _ =>
      prod_int (smooth hf j) (smooth hχ j) (compact kχ j))]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_finsetSum Finset.univ (fun i _ => hi j i), parts (smooth hf j) hχ kχ j]
  have et (i : Fin d) := transfer hf (hg i) (kg i) i j
  simp_rw [et]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum Finset.univ (fun i _ =>
    prod_int (smooth (smooth hf j) j) (smooth (hg i) i) (compact (kg i) i))]
  apply congrArg Neg.neg
  apply integral_congr_ae
  exact .of_forall fun x => by
    change (∑ i, D j (D j f) x * D i (g i) x) =
      D j (D j f) x * Euclidean.divergence φ x
    rw [← Finset.mul_sum]
    have div : (∑ i, D i (g i) x) = Euclidean.divergence φ x := by
      unfold Euclidean.divergence
      apply Finset.sum_congr rfl
      intro i _
      exact congrFun (component hφ i i) x
    rw [div]

end Green

theorem gradientTest (d : ℕ) : GradientTest d := by
  intro φ hφ kφ
  have hχ : ContDiff ℝ ∞ (Euclidean.divergence φ) := by
    unfold Euclidean.divergence
    apply ContDiff.sum
    intro i _
    exact (Green.coord i).contDiff.comp
      (show ContDiff ℝ ∞ (Euclidean.spatialDerivative φ i) from
        (hφ.fderiv_right (by simp)).clm_apply contDiff_const)
  have kχ : HasCompactSupport (Euclidean.divergence φ) := by
    apply HasCompactSupport.of_support_subset_isCompact kφ
    intro x hx
    by_contra hn
    have hsub : tsupport (fderiv ℝ φ) ⊆ tsupport φ := tsupport_fderiv_subset ℝ
    have ho : x ∉ tsupport (fderiv ℝ φ) := fun h => hn (hsub h)
    have he := image_eq_zero_of_notMem_tsupport ho
    exact hx (by simp [Euclidean.divergence, Euclidean.spatialDerivative,he])
  refine ⟨Euclidean.divergence φ,hχ,kχ,?_,?_,?_⟩
  · apply (PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp
    apply continuous_pi
    intro i
    exact (Green.smooth hχ i).continuous
  · apply HasCompactSupport.of_support_subset_isCompact kχ
    intro x hx
    by_contra hn
    have hsub : tsupport (fderiv ℝ (Euclidean.divergence φ)) ⊆
        tsupport (Euclidean.divergence φ) := tsupport_fderiv_subset ℝ
    have ho : x ∉ tsupport (fderiv ℝ (Euclidean.divergence φ)) := fun h => hn (hsub h)
    have he := image_eq_zero_of_notMem_tsupport ho
    apply hx
    ext i
    change fderiv ℝ (Euclidean.divergence φ) x (Euclidean.basis i) = 0
    rw [he] <;> rfl
  · intro p q hp hq
    have he (x : Euclidean.Space d) :
        Euclidean.gradient p x - Euclidean.gradient q x =
          Euclidean.gradient (fun y => p y - q y) x := by
      ext i
      change fderiv ℝ p x (Euclidean.basis i) - fderiv ℝ q x (Euclidean.basis i) =
        fderiv ℝ (fun y => p y - q y) x (Euclidean.basis i)
      rw [fderiv_fun_sub (hp.differentiable (by simp) x) (hq.differentiable (by simp) x)] <;> rfl
    simp_rw [he]
    exact Green.identity hφ kφ (hp.sub hq) hχ kχ

end MMSMPhysical.LocalNative.Deterministic.PW
end
