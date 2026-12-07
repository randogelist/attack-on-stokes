import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic.FunProp
namespace AttackOnStokes.Bridges.FrechetTower

open Filter Set
open scoped Topology ContDiff Classical
noncomputable section

variable {E Y : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, NormedAddCommGroup (Y j)] [∀ j, NormedSpace ℝ (Y j)]

def coherent (p : ∀ j, E (j+1) →L[ℝ] E j) : Submodule ℝ (∀ j, E j) where
  carrier := {x | ∀ j, p j (x (j+1)) = x j}
  zero_mem' := by simp
  add_mem' {x y} hx hy j := by change p j (x (j+1) + y (j+1)) = _; rw [map_add,hx j,hy j]; rfl
  smul_mem' r x hx j := by change p j (r • x (j+1)) = _; rw [map_smul,hx j]; rfl

theorem closed (p : ∀ j, E (j+1) →L[ℝ] E j) : IsClosed (coherent p : Set (∀ j, E j)) := by
  change IsClosed {x : (∀ j,E j) | ∀ j, p j (x (j+1)) = x j}
  simp only [ofPred_forall]
  exact isClosed_iInter (fun j => isClosed_eq ((p j).continuous.comp (continuous_apply _)) (continuous_apply _))

instance {p : ∀ j, E (j+1) →L[ℝ] E j} [∀ j, CompleteSpace (E j)] : CompleteSpace (coherent p) :=
  (closed p).completeSpace_coe

def ev (p : ∀ j, E (j+1) →L[ℝ] E j) (j : ℕ) : coherent p →L[ℝ] E j :=
  (ContinuousLinearMap.proj j : (∀ j,E j) →L[ℝ] E j).comp (coherent p).subtypeL

/-- All iterated directional difference quotients in the projective
limit itself, jointly continuous in the base point and directions. -/
def BastianiOn {p : ∀ j, E (j+1) →L[ℝ] E j} {q : ∀ j, Y (j+1) →L[ℝ] Y j}
    (f : coherent p → coherent q) (U : Set (coherent p)) : Prop :=
  ∃ D : ∀ n : ℕ, coherent p → (Fin n → coherent p) → coherent q,
    (∀ a ∈ U, ∀ h, D 0 a h = f a) ∧
    (∀ n, ContinuousOn (fun z : coherent p × (Fin n → coherent p) => D n z.1 z.2) (U ×ˢ univ)) ∧
    ∀ n a, a ∈ U → ∀ h : Fin (n+1) → coherent p,
      Tendsto (fun t : ℝ => t⁻¹ • (D n (a+t • h 0) (Fin.tail h) - D n a (Fin.tail h)))
        (𝓝[≠] 0) (𝓝 (D (n+1) a h))

theorem bastianiOfLevels (p : ∀ j, E (j+1) →L[ℝ] E j) (q : ∀ j, Y (j+1) →L[ℝ] Y j)
    (f : coherent p → coherent q) (U : Set (coherent p)) (op : IsOpen U)
    (level : ∀ j, E j → Y j)
    (cal : ∀ a ∈ U, ∀ j, (f a).1 j = level j (a.1 j))
    (smooth : ∀ a ∈ U, ∀ j, ContDiffAt ℝ ∞ (level j) (a.1 j)) : BastianiOn f U := by
  let D := fun (n : ℕ) (a : coherent p) (h : Fin n → coherent p) (j : ℕ) =>
    iteratedFDeriv ℝ n (level j) (a.1 j) (fun i => (h i).1 j)
  have lim (n) (a : coherent p) (ha : a ∈ U) (h : Fin (n+1) → coherent p) :
      Tendsto (fun t : ℝ => t⁻¹ • (D n (a+t • h 0) (Fin.tail h) - D n a (Fin.tail h)))
        (𝓝[≠] 0) (𝓝 (D (n+1) a h)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    let l := fun x => iteratedFDeriv ℝ n (level j) x (fun i => (Fin.tail h i).1 j)
    have hd := (smooth a ha j).differentiableAt_iteratedFDeriv (m := n) (by exact_mod_cast ENat.natCast_lt_top n)
    have hd' : DifferentiableAt ℝ l (a.1 j) := by
      exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => E j) (Y j) (fun i => (Fin.tail h i).1 j)).differentiableAt.comp _ hd)
    have hh := hd'.hasFDerivAt.hasLineDerivAt (v := (h 0).1 j)
    have ht := hh.tendsto_slope_zero
    change Tendsto (fun t : ℝ => t⁻¹ • (l (a.1 j+t • (h 0).1 j) - l (a.1 j))) _ _
    rw [show D (n+1) a h j = fderiv ℝ l (a.1 j) ((h 0).1 j) from hd.iteratedFDeriv_succ_apply_left']
    exact ht
  have stay (a : coherent p) (ha : a ∈ U) (v : coherent p) : ∀ᶠ t : ℝ in 𝓝[≠] 0, a+t • v ∈ U := by
    have hc : Continuous (fun t : ℝ => a+t • v) := by fun_prop
    exact (hc.continuousAt.eventually (op.mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds
  have mem (n : ℕ) (a : coherent p) (ha : a ∈ U) (h : Fin n → coherent p) : D n a h ∈ coherent q := by
    induction n generalizing a with
    | zero =>
      have eq : D 0 a h = (f a).1 := funext (fun j => (cal a ha j).symm)
      rw [eq]; exact (f a).2
    | succ n ih =>
      apply (closed q).mem_of_tendsto (lim n a ha h)
      filter_upwards [stay a ha (h 0)] with t ht
      exact (coherent q).smul_mem _ ((coherent q).sub_mem (ih _ ht _) (ih _ ha _))
  let J := fun n a h => if ha : a ∈ U then (⟨D n a h,mem n a ha h⟩ : coherent q) else 0
  have spec (n) (a : coherent p) (ha : a ∈ U) (h) : (J n a h).1 = D n a h := by simp [J,ha]
  refine ⟨J,?_,?_,?_⟩
  · intro a ha h; apply Subtype.ext; rw [spec _ _ ha]; exact funext fun j => (cal _ ha j).symm
  · intro n z hz
    apply tendsto_subtype_rng.mpr
    apply continuousWithinAt_pi.mpr
    intro j
    have h1 := (smooth z.1 hz.1 j).continuousAt_iteratedFDeriv (k := n) (by exact_mod_cast (le_top (a := (n : ℕ∞))))
    have h2 : Continuous (fun h : Fin n → coherent p => fun i => (h i).1 j) := continuous_pi fun i => (ev p j).continuous.comp (continuous_apply i)
    have h3 := h1.comp ((ev p j).continuous.comp continuous_fst).continuousAt
    have hc : ContinuousAt (fun w : coherent p × (Fin n → coherent p) => D n w.1 w.2 j) z :=
      h3.eval ((h2.comp continuous_snd).continuousAt)
    exact hc.continuousWithinAt.congr (fun w hw => congrFun (spec _ _ hw.1 _) _) (congrFun (spec _ _ hz.1 _) _)
  · intro n a ha h
    apply tendsto_subtype_rng.mpr
    rw [spec _ _ ha]
    apply (lim n a ha h).congr'
    filter_upwards [stay a ha (h 0)] with t ht
    change _ = t⁻¹ • ((J n (a+t • h 0) (Fin.tail h)).1 - (J n a (Fin.tail h)).1)
    rw [spec _ _ ht,spec _ _ ha]

end
end AttackOnStokes.Bridges.FrechetTower
