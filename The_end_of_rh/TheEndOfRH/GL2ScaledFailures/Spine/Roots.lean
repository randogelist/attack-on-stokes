import TheEndOfRH.GL2LitSymClassical.Spine.Supplier

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled

open Filter GrandRHGL12.Arithmetic R07GL2.GoodGrid R07GL2.GoodEuler R07GL2.LitSym
open scoped NumberField ENNReal Topology Classical

universe u
variable {K : Type u} [Field K] [NumberField K]

variable {D : Parameters K} {F : CuspEigen K}
open scoped BigOperators

private theorem product_cont {ι : Type*} (s : Finset ι) (x : ι → ℝ) :
    ContinuousOn (fun z : ℝ => ∏ j ∈ s, linearFactor (x j) z)
      (Set.Icc (0 : ℝ) (1/4)) :=
  continuousOn_finsetProd (f := fun j => linearFactor (x j))
    (t := Set.Icc (0 : ℝ) (1/4)) s (fun _ _ => (linearFactor_continuous _).continuousOn)

private theorem split_factor {ι : Type*} (s : Finset ι) (x : ι → ℝ) (i : ι)
    {t : ℝ} (ht : 0 < t) (hi : i ∈ s) (he : 2 * x i = t) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc (0 : ℝ) (1/4)) ∧
      ∀ z : ℝ, (∏ j ∈ s, linearFactor (x j) z) = (z - t) * g z := by
  refine ⟨_, product_cont (s.erase i) x, ?_⟩
  intro z
  have hx : 0 < x i := by linarith only [he, ht]
  rw [← Finset.mul_prod_erase s (fun j => linearFactor (x j) z) hi]
  rw [show linearFactor (x i) z = z - t by rw [linearFactor, if_pos hx, he]]

private theorem remove_one (P : RegularPart K) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4)
    (hz : leading (reflected D F P) t = 0) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Set.Icc (0 : ℝ) (1/4)) ∧
      ∀ z : ℝ, removedPolynomial D F z = (z - t) * g z := by
  let a : PrimePlace K → ℝ := fun v => thetaOn D F (.inl v)
  let b : NumberField.InfinitePlace K → ℝ := fun v => thetaOn D F (.inr v)
  obtain ⟨v, hv, he⟩ := reflected_divisor (D := D) (F := F) P ht hu hz
  cases v with
  | inl v =>
    obtain ⟨g, hg, eg⟩ := split_factor F.bad a v ht hv he
    refine ⟨_, hg.mul (product_cont Finset.univ b), ?_⟩
    intro z
    change (∏ w ∈ F.bad, linearFactor (a w) z) * (∏ w, linearFactor (b w) z) =
      (z - t) * (g z * ∏ w, linearFactor (b w) z)
    rw [eg z, mul_assoc]
  | inr v =>
    obtain ⟨g, hg, eg⟩ := split_factor Finset.univ b v ht (Finset.mem_univ v) he
    refine ⟨_, (product_cont F.bad a).mul hg, ?_⟩
    intro z
    change (∏ w ∈ F.bad, linearFactor (a w) z) * (∏ w, linearFactor (b w) z) =
      (z - t) * ((∏ w ∈ F.bad, linearFactor (a w) z) * g z)
    rw [eg z, mul_left_comm]

/-- At each positive zero, split off one linear factor. The remaining
function is continuous on a compact interval, even for multiple zeros. -/
theorem root_bound (P : RegularPart K) {t : ℝ} (ht : 0 < t) (hu : t ≤ 1/4)
    (hz : leading (reflected D F P) t = 0) :
    ∃ L : ℝ, 0 < L ∧ ∀ z ∈ Set.Icc (0 : ℝ) (1/4),
      |leading (reflected D F P) z| ≤ L * |z - t| := by
  obtain ⟨g, hg, eg⟩ := remove_one P ht hu hz
  let H : ℝ → ℝ := fun z => ((2 : ℝ)^(1+z) - 1) *
    (z^(poleTotal F P.shape - 1) * (P.W z * g z))
  have hc : Continuous (fun z : ℝ => (2 : ℝ)^(1+z) - 1) := by
    fun_prop (disch := norm_num)
  have hp : Continuous (fun z : ℝ => z^(poleTotal F P.shape - 1)) := by fun_prop
  have hH : ContinuousOn H (Set.Icc (0 : ℝ) (1/4)) :=
    hc.continuousOn.mul (hp.continuousOn.mul (P.cont.mul hg))
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro z hz'
  have h := hB z hz'
  rw [Real.norm_eq_abs] at h
  have he : leading (reflected D F P) z = H z * (z - t) := by
    unfold leading reflected H
    rw [eg z]
    ring
  rw [he, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (h.trans ((le_abs_self B).trans (le_add_of_nonneg_right zero_le_one))) (abs_nonneg _)

end R07GL2.Scaled
end
