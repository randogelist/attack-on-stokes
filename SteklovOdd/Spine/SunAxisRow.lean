import Spine.SunAxisSlope
import Spine.SunAxisMeasure

/-! Transfer the two Stieltjes integrals to the density of the drop.
The transfer over the entire half-circle also supplies row integrability
across the intervening gap. -/

namespace SteklovOdd

open Set Filter MeasureTheory

variable {μ : Measure ℝ} [IsLocallyFiniteMeasure μ]
variable {u : ℝ → ℝ} {a b τ k : ℝ}

private theorem sunDX_rows (ν : Measure ℝ) [IsLocallyFiniteMeasure ν] :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) Real.pi),
      IntegrableOn (sunDX x) (Ioc (0:ℝ) Real.pi) ν := by
  rw [restrict_Ioo_eq_restrict_Ioc]
  haveI : IsFiniteMeasure (ν.restrict (Ioc (0:ℝ) Real.pi)) :=
    isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
  exact (sunDX_integrable (ν.restrict (Ioc (0:ℝ) Real.pi))).prod_right_ae

private theorem sunDX_ae {x : ℝ} (hx : x ∈ Ioo (0:ℝ) Real.pi) (z : ℝ → ℝ) :
    (fun y => sunDX x y * z y) =ᵐ[volume.restrict (Ioc (0:ℝ) Real.pi)]
      (fun y => sunD x y * z y) := by
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi)),
    ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy hne
  exact congrArg (· * z y) (sunK_sub_add hx hy hne.symm)

private theorem sun_row_extend {z : ℝ → ℝ} {x : ℝ}
    (hi : IntegrableOn (fun y => sunD x y * z y) (Ioc (0:ℝ) Real.pi))
    (hz : ∀ y, y ∉ Ioc (0:ℝ) Real.pi → z y = 0) :
    ∀ l r, IntervalIntegrable (fun y => sunD x y * z y) volume l r := by
  have he : (Ioc (0:ℝ) Real.pi).indicator (fun y => sunD x y * z y) =
      fun y => sunD x y * z y := by
    funext y
    by_cases h : y ∈ Ioc (0:ℝ) Real.pi
    · exact indicator_of_mem h _
    · simp [h, hz y h]
  have hi' := (integrable_indicator_iff measurableSet_Ioc).mpr hi
  rw [he] at hi'
  exact fun _ _ => hi'.intervalIntegrable

theorem SunDrop.rows (h : SunDrop u μ) (ha : a ∈ Ioo (0:ℝ) Real.pi)
    (hb : Real.pi-b ∈ Ioo (0:ℝ) Real.pi) (hk : 0 < k)
    (hi : Integrable (sunDropSlope μ a b τ k))
    (hn : ∀ᵐ y, 0 ≤ sunDropSlope μ a b τ k y)
    (hp : ∀ l r, 0 ≤ l → l ≤ r → r ≤ Real.pi →
      (∫ x in l..r, sunDropSlope μ a b τ k x) = u l-u r) :
    ∀ᵐ x ∂volume.restrict (Ioo (0:ℝ) Real.pi),
      SunLogRow (a-b) a τ k (sunDropSlope μ a b τ k) x := by
  let z := sunDropSlope μ a b τ k
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := 0) (b := Real.pi)),
    sunDX_rows μ, ae_restrict_of_ae (Measure.ae_ne volume a),
    ae_restrict_of_ae (Measure.ae_ne volume (Real.pi-b))] with x hx hx' hxa hxb
  have he := sunDX_ae hx z
  have hD := (h.transfer hi hn hp (s := 0) (t := Real.pi) le_rfl le_rfl hx').1
  have hfull : IntegrableOn (fun y => sunD x y * z y) (Ioc (0:ℝ) Real.pi) :=
    Integrable.congr hD he
  have hz (y : ℝ) (hy : y ∉ Ioc (0:ℝ) Real.pi) : z y = 0 := by
    unfold z sunDropSlope
    exact indicator_of_notMem hy _
  have part (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ Real.pi) :
      (∫ y in Ioc s t, sunDX x y ∂μ) = ∫ y in s..t, sunD x y * z y := by
    have hsub : Ioc s t ⊆ Ioc (0:ℝ) Real.pi :=
      fun _ hy => ⟨hs.trans_lt hy.1, hy.2.trans ht⟩
    rw [intervalIntegral.integral_of_le hst, (h.transfer hi hn hp hs ht (hx'.mono_set hsub)).2]
    exact integral_congr_ae (he.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl)))
  refine ⟨sun_row_extend hfull hz, ?_⟩
  have hra : sunR (a-b) a = Real.pi-b := by unfold sunR; ring
  have h₁ : sunDX x a = sunD x a := sunK_sub_add hx ha hxa
  have h₂ : sunDX x (Real.pi-b) = sunD x (Real.pi-b) := sunK_sub_add hx hb hxb
  rw [hra, sunDropSlope_eq μ a b τ hk ⟨hx.1, hx.2.le⟩, sunDropField,
    part 0 a le_rfl ha.1.le ha.2.le, part (Real.pi-b) Real.pi hb.1.le hb.2.le le_rfl, h₁, h₂]

#print axioms SunDrop.rows

end SteklovOdd
