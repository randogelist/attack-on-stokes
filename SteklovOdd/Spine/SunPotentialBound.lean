import Spine.SunPotentialModes
import Spine.SunAbelLimit

/-! Passing the uniform approximation estimate to both limits requires
only pointwise convergence at each stage. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

private theorem sunPotential_fatou {μ : Measure ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {b : ℕ → ℝ} {B : ℝ}
    (hi : ∀ i, Integrable (F i) μ) (hp : ∀ i x, 0 ≤ F i x)
    (hu : ∀ i, (∫ x, F i x ∂μ) ≤ b i)
    (ht : ∀ x, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (hb : Tendsto b atTop (𝓝 B)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  have aux (c : ℝ) (hc : B < c) : Integrable f μ ∧ (∫ x, f x ∂μ) ≤ c := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hb.eventually (eventually_lt_nhds hc))
    have hshift : Tendsto (fun i : ℕ => N + i) atTop atTop := by
      refine tendsto_atTop.2 ?_
      intro k
      filter_upwards [eventually_ge_atTop k] with i hi'
      omega
    exact sun_fatou_bound (F := fun i => F (N+i)) (fun i => hi (N+i))
      (fun i => Eventually.of_forall (hp (N+i)))
      (fun i => (hu (N+i)).trans (hN (N+i) (by omega)).le)
      (Eventually.of_forall fun x => (ht x).comp hshift)
  refine ⟨(aux (B+1) (lt_add_one _)).1, ?_⟩
  by_contra! h
  obtain ⟨c, hc, hc'⟩ := exists_between h
  exact hc'.not_ge (aux c hc).2

private theorem sunPotentialSmooth_sq (p : TrigPoly) {f : ℝ → ℝ} {r : ℝ}
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (hr : r ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun x => (sunPotentialSmooth p r x - f x)^2) (Ico (0 : ℝ) (2*Real.pi)) ∧
    (∫ x in Ico (0 : ℝ) (2*Real.pi), (sunPotentialSmooth p r x - f x)^2) ≤
      4 * (1-r) * dirichletEnergy p +
        2 * ∫ x in Ico (0 : ℝ) (2*Real.pi), ((trigEval p x - p.1 0) - f x)^2 := by
  let D := Ico (0 : ℝ) (2*Real.pi)
  let u := fun x => trigEval p x - p.1 0
  let v := sunPotentialSmooth p r
  have hmem {g : ℝ → ℝ} (h : Continuous g) : MemLp g 2 (volume.restrict D) :=
    (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
      ((h.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)
  have hu : MemLp u 2 (volume.restrict D) :=
    hmem ((analyticOnNhd_trigEval p).continuous.sub continuous_const)
  have hv : MemLp v 2 (volume.restrict D) := hmem (sunPotentialSmooth_continuous p r)
  have hi : IntegrableOn (fun x => (v x - f x)^2) D := (hv.sub hf).integrable_sq
  have hj : IntegrableOn (fun x => 2 * (u x - v x)^2) D := (hu.sub hv).integrable_sq.const_mul 2
  have hk : IntegrableOn (fun x => 2 * (u x - f x)^2) D := (hu.sub hf).integrable_sq.const_mul 2
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ x in D, 2 * (u x - v x)^2 + 2 * (u x - f x)^2 := by
      refine integral_mono hi (hj.add hk) ?_
      intro x
      change (v x - f x)^2 ≤ 2 * (u x - v x)^2 + 2 * (u x - f x)^2
      linarith only [sq_nonneg (2 * u x - v x - f x)]
    _ ≤ _ := by
      rw [integral_add hj hk, integral_const_mul, integral_const_mul]
      have hgap : (∫ x in D, (u x - v x)^2) ≤ 2 * (1-r) * dirichletEnergy p :=
        sunPotentialSmooth_error p hr
      refine add_le_add ?_ le_rfl
      linarith only [hgap]

theorem sunPotentialSmooth_boundary {p : ℕ → TrigPoly} {f : ℝ → ℝ} {σ : ℝ}
    {P : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ico (0 : ℝ) (2*Real.pi))))
    (hp : Tendsto (fun n => dirichletEnergy (p n)) atTop (𝓝 σ))
    (ht : Tendsto (fun n => ∫ x in Ico (0 : ℝ) (2*Real.pi),
      ((trigEval (p n) x - (p n).1 0) - f x)^2) atTop (𝓝 0))
    (ha : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ x,
      Tendsto (fun n => sunPotentialSmooth (p n) r x) atTop (𝓝 (P r x)))
    (hl : ∀ x, Tendsto (fun r => P r x) (𝓝[<] (1 : ℝ)) (𝓝 (L x))) :
    L =ᵐ[volume.restrict (Ico (0 : ℝ) (2*Real.pi))] f := by
  let D := Ico (0 : ℝ) (2*Real.pi)
  have aux (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      IntegrableOn (fun x => (P r x - f x)^2) D ∧
      (∫ x in D, (P r x - f x)^2) ≤ 4 * (1-r) * σ := by
    have hu (i : ℕ) := sunPotentialSmooth_sq (p i) hf hr
    have hb := (hp.const_mul (4 * (1-r))).add (ht.const_mul (2 : ℝ))
    rw [mul_zero, add_zero] at hb
    exact sunPotential_fatou (μ := volume.restrict D)
      (F := fun i x => (sunPotentialSmooth (p i) r x - f x)^2) (f := fun x => (P r x - f x)^2)
      (fun i => (hu i).1) (fun _ _ => sq_nonneg _) (fun i => (hu i).2)
      (fun x => ((ha r hr x).sub_const (f x)).pow 2) hb
  obtain ⟨r, hr, hlim⟩ := sun_abel_radii
  have hr' : Tendsto r atTop (𝓝 1) := (tendsto_nhdsWithin_iff.mp hlim).1
  have hb := ((hr'.const_sub (1 : ℝ)).const_mul (4 : ℝ)).mul_const σ
  rw [sub_self, mul_zero, zero_mul] at hb
  obtain ⟨hi, hu⟩ := sunPotential_fatou (μ := volume.restrict D)
    (F := fun i x => (P (r i) x - f x)^2) (f := fun x => (L x - f x)^2)
    (fun i => (aux (r i) (hr i)).1) (fun _ _ => sq_nonneg _)
    (fun i => (aux (r i) (hr i)).2) (fun x => (((hl x).comp hlim).sub_const (f x)).pow 2) hb
  have hn : ∀ x, 0 ≤ (L x - f x)^2 := fun _ => sq_nonneg _
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp (le_antisymm hu (integral_nonneg hn))
  filter_upwards [hz] with x hx
  change (L x - f x)^2 = 0 at hx
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)

#print axioms sunPotentialSmooth_boundary

end SteklovOdd
