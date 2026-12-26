import Spine.SunAxisOrdered
import Spine.SunKrad

/-! Pair the two sides of each occupied arc for a continuous kernel.
Abel convergence then gives the same formula for the singular potential. -/

namespace SteklovOdd

open Set Filter Topology MeasureTheory

theorem SunAxisArcs.kernel_cont {E : Set ℝ} {a b β τ : ℝ} {g K : ℝ → ℝ}
    (h : SunAxisArcs E a b β τ g) (hc : Continuous K)
    (hp : Function.Periodic K (2*Real.pi)) (x : ℝ) :
    (∫ y in E, K (x+β-y)*g y) =
      (∫ y in (0:ℝ)..a, (K (x-y)+K (x+y))*g (y+β)) +
      (∫ y in Real.pi-b..Real.pi, (K (x-y)+K (x+y))*g (y+β)) := by
  let f (y : ℝ) := K (x+β-y)*g y
  let F (y : ℝ) := K (x-y)*g (y+β)
  let G (y : ℝ) := K (x+y)*g (y+β)
  have hf : Continuous f := (hc.comp (continuous_const.sub continuous_id)).mul h.continuous
  have hf' : Function.Periodic f (2*Real.pi) := by
    intro y
    unfold f
    rw [show x+β-(y+2*Real.pi) = x+β-y-2*Real.pi by ring, hp.sub_eq, h.periodic y]
  have hfg (y : ℝ) : f (y+β) = F y := by
    unfold f F
    rw [show x+β-(y+β) = x-y by ring]
  have hF : Continuous F :=
    (hc.comp (continuous_const.sub continuous_id)).mul (h.continuous.comp
      (continuous_id.add continuous_const))
  have hG : Continuous G :=
    (hc.comp (continuous_const.add continuous_id)).mul (h.continuous.comp
      (continuous_id.add continuous_const))
  have hneg (y : ℝ) : F (-y) = G y := by
    unfold F G
    rw [sub_neg_eq_add, h.axis]
  have href (y : ℝ) : F (2*Real.pi-y) = G y := by
    rw [← hfg, show 2*Real.pi-y+β = -y+β+2*Real.pi by ring, hf' (-y+β), hfg, hneg]
  have h₁ : (∫ y in -a..0, F y) = ∫ y in (0:ℝ)..a, G y := by
    have he := intervalIntegral.integral_comp_neg F (a := 0) (b := a)
    simp only [hneg, neg_zero] at he
    exact he.symm
  have h₂ : (∫ y in Real.pi..Real.pi+b, F y) = ∫ y in Real.pi-b..Real.pi, G y := by
    have he := intervalIntegral.integral_comp_sub_left (a := Real.pi-b) (b := Real.pi)
      F (2*Real.pi)
    simp only [href] at he
    rw [show 2*Real.pi-Real.pi = Real.pi by ring,
      show 2*Real.pi-(Real.pi-b) = Real.pi+b by ring] at he
    exact he.symm
  have he := h.moments f hf hf'
  simp only [hfg] at he
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (-a) 0) (hF.intervalIntegrable 0 a),
    ← intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (Real.pi-b) Real.pi) (hF.intervalIntegrable Real.pi (Real.pi+b)),
    h₁, h₂] at he
  simp only [add_mul]
  change (∫ y in E, f y) = (∫ y in (0:ℝ)..a, F y + G y) +
    (∫ y in Real.pi-b..Real.pi, F y + G y)
  rw [intervalIntegral.integral_add (hF.intervalIntegrable 0 a) (hG.intervalIntegrable 0 a),
    intervalIntegral.integral_add (hF.intervalIntegrable (Real.pi-b) Real.pi)
      (hG.intervalIntegrable (Real.pi-b) Real.pi), he, add_comm (∫ y in (0:ℝ)..a, G y)]

private theorem sun_axis_cont_memLp {w : ℝ → ℝ} (hw : Continuous w) :
    MemLp w 2 (volume.restrict (Ico (0:ℝ) (2*Real.pi))) :=
  (memLp_two_iff_integrable_sq hw.aestronglyMeasurable).mpr
    ((hw.pow 2).integrableOn_Icc.mono_set Ico_subset_Icc_self)

private theorem sun_axis_pair_integral {K w : ℝ → ℝ} {l u : ℝ} (hlu : l ≤ u)
    (hk : ∀ t : ℝ, K (-t) = K t)
    (hi : ∀ t : ℝ, IntegrableOn (fun y => K (t-y)*w y) (Ioc l u)) (x : ℝ) :
    (∫ y in l..u, (K (x-y)+K (x+y))*w y) =
      (∫ y in Ioc l u, K (x-y)*w y) + (∫ y in Ioc l u, K (-x-y)*w y) := by
  rw [intervalIntegral.integral_of_le hlu, ← integral_add (hi x) (hi (-x))]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  simp only [show -x-y = -(x+y) by ring, hk, add_mul]

private theorem sun_axis_rad_neg {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) (t : ℝ) :
    sunKrad r (-t) = sunKrad r t := by
  have he : sunAbelRadius r (-t) = sunAbelRadius r t := by
    apply (sq_eq_sq₀ (sunAbelRadius_pos hr _).le (sunAbelRadius_pos hr _).le).mp
    rw [sunAbelRadius_sq hr.1.le, sunAbelRadius_sq hr.1.le, Real.cos_neg]
  unfold sunKrad
  rw [he]

theorem sun_axis_pair_tendsto {w : ℝ → ℝ} (hw : Continuous w)
    {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ Real.pi) (x : ℝ) :
    Tendsto (fun r => ∫ y in l..u, (sunKrad r (x-y)+sunKrad r (x+y))*w y)
      (𝓝[<] (1:ℝ)) (𝓝 (∫ y in l..u, (sunK (x-y)+sunK (x+y))*w y)) := by
  have hs : Ioc l u ⊆ Ico (0:ℝ) (2*Real.pi) := by
    intro y hy
    exact ⟨hl.trans hy.1.le, by linarith only [hy.2, hu, Real.pi_pos]⟩
  have hW := sun_axis_cont_memLp hw
  have hi (t : ℝ) : IntegrableOn (fun y => sunK (t-y)*w y) (Ioc l u) := by
    have hi' : IntegrableOn (fun y => sunK (t-y)*w y) (Ico (0:ℝ) (2*Real.pi)) :=
      (sunK_row_memLp t).integrable_mul hW
    exact hi'.mono_set hs
  rw [sun_axis_pair_integral hlu sunK_neg hi x]
  refine ((sunKrad_integral_tendsto hs hW x).add
    (sunKrad_integral_tendsto hs hW (-x))).congr' ?_
  have he : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  filter_upwards [he] with r hr
  have hj (t : ℝ) : IntegrableOn (fun y => sunKrad r (t-y)*w y) (Ioc l u) := by
    have hc : Continuous (fun y => sunKrad r (t-y)*w y) :=
      ((sunKrad_cont hr).comp (continuous_const.sub continuous_id)).mul hw
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  exact (sun_axis_pair_integral hlu (sun_axis_rad_neg hr) hj x).symm

theorem SunAxisArcs.kernel {E : Set ℝ} {a b β τ : ℝ} {g : ℝ → ℝ}
    (h : SunAxisArcs E a b β τ g) (hs : E ⊆ Ico (0:ℝ) (2*Real.pi)) (x : ℝ) :
    (∫ y in E, sunK (x+β-y)*g y) =
      (∫ y in (0:ℝ)..a, (sunK (x-y)+sunK (x+y))*g (y+β)) +
      (∫ y in Real.pi-b..Real.pi, (sunK (x-y)+sunK (x+y))*g (y+β)) := by
  have hw : Continuous (fun y => g (y+β)) := h.continuous.comp (continuous_id.add continuous_const)
  have ha := h.width.trans_le h.order
  have h₁ := sun_axis_pair_tendsto hw (le_refl 0) ha.le
    (by linarith only [h.width, h.separated]) x
  have h₂ := sun_axis_pair_tendsto hw (l := Real.pi-b) (u := Real.pi)
    (by linarith only [ha, h.separated]) (sub_le_self _ h.width.le) le_rfl x
  apply tendsto_nhds_unique (sunKrad_integral_tendsto hs (sun_axis_cont_memLp h.continuous) (x+β))
  refine (h₁.add h₂).congr' ?_
  have he : ∀ᶠ r in 𝓝[<] (1:ℝ), r ∈ Ioo (0:ℝ) 1 := Ioo_mem_nhdsLT zero_lt_one
  filter_upwards [he] with r hr
  exact (h.kernel_cont (sunKrad_cont hr) (sunKrad_periodic hr) x).symm

#print axioms SunAxisArcs.kernel_cont
#print axioms sun_axis_pair_tendsto
#print axioms SunAxisArcs.kernel

end SteklovOdd
