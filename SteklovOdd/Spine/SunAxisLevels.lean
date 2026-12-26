import Spine.SunAxisMass
import Spine.SunAxisCut
import Mathlib.Topology.Order.IntermediateValue

/-! Strict monotonicity on one semicircle rules out all positive-measure
level sets. A centered unit trace therefore crosses both cut levels in
the open semicircle and the two tails recover the selected set. -/

namespace SteklovOdd

open Set Filter MeasureTheory

private theorem sun_axis_repr {β : ℝ} {g : ℝ → ℝ}
    (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β)) (x : ℝ) :
    ∃ t ∈ Icc (0:ℝ) Real.pi, ∃ n : ℤ, g x = g (t+β) ∧
      (x = t+β+n • (2*Real.pi) ∨ x = -t+β+n • (2*Real.pi)) := by
  let y := toIcoMod Real.two_pi_pos (-Real.pi) (x-β)
  let n := toIcoDiv Real.two_pi_pos (-Real.pi) (x-β)
  have hy : y ∈ Ico (-Real.pi) (-Real.pi+2*Real.pi) :=
    toIcoMod_mem_Ico Real.two_pi_pos (-Real.pi) (x-β)
  have he : y + n • (2*Real.pi) = x-β := by
    simp only [y, n, toIcoMod_add_toIcoDiv_zsmul]
  have hx : x = y+β+n • (2*Real.pi) := by linarith only [he]
  have hv : g x = g (y+β) := by
    calc g x = g (y+β+n • (2*Real.pi)) := congrArg g hx
         _ = _ := hp.zsmul n (y+β)
  refine ⟨|y|, ⟨abs_nonneg _, abs_le.mpr ⟨hy.1, by linarith only [hy.2]⟩⟩, n, ?_⟩
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h]
    exact ⟨hv, Or.inl hx⟩
  · rw [abs_of_nonpos h, neg_neg]
    exact ⟨hv.trans (haxis y).symm, Or.inr hx⟩

theorem sun_axis_ae_ne {β : ℝ} {g : ℝ → ℝ}
    (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β))
    (hanti : StrictAntiOn (fun x => g (x+β)) (Icc (0:ℝ) Real.pi)) (v : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), g x ≠ v := by
  by_cases hv : ∃ t ∈ Icc (0:ℝ) Real.pi, g (t+β) = v
  · obtain ⟨t, ht, htv⟩ := hv
    have h₁ (n : ℤ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ t+β+n • (2*Real.pi) :=
      Measure.ae_ne volume _
    have h₂ (n : ℤ) : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ -t+β+n • (2*Real.pi) :=
      Measure.ae_ne volume _
    filter_upwards [ae_all_iff.mpr h₁, ae_all_iff.mpr h₂] with x hx hy
    intro he
    obtain ⟨s, hs, n, hgs, hns⟩ := sun_axis_repr hp haxis x
    have hst : s = t := hanti.injOn hs ht (hgs.symm.trans (he.trans htv.symm))
    subst s
    exact hns.elim (hx n) (hy n)
  · apply Eventually.of_forall
    intro x he
    obtain ⟨s, hs, _, hgs, _⟩ := sun_axis_repr hp haxis x
    exact hv ⟨s, hs, hgs.symm.trans he⟩

private theorem sun_axis_nonzero {E : Set ℝ} {g : ℝ → ℝ}
    (hi : IntegrableOn g E) (hm : (∫ x in E, g x) = 0)
    (hu : (∫ x in E, g x ^ 2) = 1) (hn : ∀ᵐ x ∂volume.restrict E, 0 ≤ g x) :
    False := by
  have he : g =ᵐ[volume.restrict E] 0 := (integral_eq_zero_iff_of_nonneg_ae hn hi).mp hm
  have hz : (∫ x in E, g x ^ 2) = ∫ _x in E, (0:ℝ) := by
    apply integral_congr_ae
    filter_upwards [he] with x hx
    change g x = 0 at hx
    simp [hx]
  rw [hu, integral_zero] at hz
  exact one_ne_zero hz

theorem sun_axis_endpoints {E : Set ℝ} {α β q : ℝ} {g : ℝ → ℝ}
    (hs : E ⊆ Ico (0:ℝ) (2*Real.pi)) (he : MeasurableSet E)
    (hv : volume E = ENNReal.ofReal (2*Real.pi*α)) (hα : α ∈ Ioo (0:ℝ) 1)
    (hg : Continuous g) (hp : Function.Periodic g (2*Real.pi))
    (haxis : ∀ x : ℝ, g (-x+β) = g (x+β))
    (hanti : StrictAntiOn (fun x => g (x+β)) (Icc (0:ℝ) Real.pi))
    (hmean : (∫ x in E, g x) = 0) (hunit : (∫ x in E, g x ^ 2) = 1)
    (hcut : ∀ᵐ x ∂volume.restrict (Ico (0:ℝ) (2*Real.pi)),
      (q < g x ^ 2 → x ∈ E) ∧ (g x ^ 2 < q → x ∉ E)) :
    0 < q ∧ ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a+b < Real.pi ∧
      g (a+β) = Real.sqrt q ∧ g (Real.pi-b+β) = -Real.sqrt q := by
  have hn := sun_axis_ae_ne hp haxis hanti
  have hχ := (ae_restrict_iff' measurableSet_Ico).mp hcut
  have hq : 0 < q := by
    by_contra! h
    have heq : Ico (0:ℝ) (2*Real.pi) =ᵐ[volume] E := by
      filter_upwards [hχ, hn 0] with x hx hx'
      exact propext ⟨fun hi => (hx hi).1 (h.trans_lt (sq_pos_of_ne_zero hx')), fun hi => hs hi⟩
    have hw := measure_congr heq
    rw [Real.volume_Ico, sub_zero, hv] at hw
    exact ((ENNReal.ofReal_lt_ofReal_iff Real.two_pi_pos).mpr
      (show 2*Real.pi*α < 2*Real.pi by
        simpa only [mul_one] using mul_lt_mul_of_pos_left hα.2 Real.two_pi_pos)).ne hw.symm
  let τ := Real.sqrt q
  have ht : 0 < τ := Real.sqrt_pos.2 hq
  have htq : τ ^ 2 = q := Real.sq_sqrt hq.le
  have hlarge : ∀ᵐ x ∂volume.restrict E, τ < g x ∨ g x < -τ := by
    filter_upwards [ae_restrict_mem (μ := volume) he, ae_restrict_of_ae hχ,
      ae_restrict_of_ae (hn τ), ae_restrict_of_ae (hn (-τ))] with x hx hxe h₁ h₂
    by_contra! h
    have hu := lt_of_le_of_ne h.1 h₁
    have hl := lt_of_le_of_ne h.2 (Ne.symm h₂)
    apply (hxe (hs hx)).2 _ hx
    nlinarith only [htq, mul_pos (sub_pos.mpr hu) (sub_pos.mpr hl)]
  let G (x : ℝ) := g (x+β)
  have hi : IntegrableOn g E :=
    hg.integrableOn_Icc.mono_set (hs.trans Ico_subset_Icc_self)
  have hb (x : ℝ) : G Real.pi ≤ g x ∧ g x ≤ G 0 := by
    obtain ⟨t, hT, _, hxt, _⟩ := sun_axis_repr hp haxis x
    rw [hxt]
    exact ⟨hanti.antitoneOn hT ⟨Real.pi_pos.le, le_rfl⟩ hT.2,
      hanti.antitoneOn ⟨le_rfl, Real.pi_pos.le⟩ hT hT.1⟩
  have h0 : τ < G 0 := by
    by_contra! h
    refine sun_axis_nonzero (g := fun x => -g x) (Integrable.neg hi)
      (by rw [integral_neg, hmean, neg_zero]) (by simpa only [neg_sq] using hunit) ?_
    filter_upwards [hlarge] with x hx
    rcases hx with hx | hx <;> linarith only [hx, (hb x).2, h, ht]
  have hπ : G Real.pi < -τ := by
    by_contra! h
    apply sun_axis_nonzero hi hmean hunit
    filter_upwards [hlarge] with x hx
    rcases hx with hx | hx <;> linarith only [hx, (hb x).1, h, ht]
  have hc : Continuous G := hg.comp (continuous_id.add continuous_const)
  obtain ⟨a, ha, heA⟩ := intermediate_value_Icc' Real.pi_pos.le hc.continuousOn
    (show τ ∈ Icc (G Real.pi) (G 0) from ⟨by linarith only [hπ, ht], h0.le⟩)
  obtain ⟨c, hC, heC⟩ := intermediate_value_Icc' Real.pi_pos.le hc.continuousOn
    (show -τ ∈ Icc (G Real.pi) (G 0) from ⟨hπ.le, by linarith only [h0, ht]⟩)
  have ha0 : 0 < a := ha.1.lt_of_ne (by
    intro h
    rw [← h] at heA
    exact h0.ne heA.symm)
  have hcπ : c < Real.pi := hC.2.lt_of_ne (by
    intro h
    rw [h] at heC
    exact hπ.ne heC)
  have hac : a < c := by
    by_contra! h
    have h' : G a ≤ G c := hanti.antitoneOn hC ha h
    linarith only [heA, heC, h', ht]
  refine ⟨hq, a, Real.pi-c, ha0, sub_pos.mpr hcπ, by linarith only [hac], heA, ?_⟩
  rw [sub_sub_cancel]
  exact heC

#print axioms sun_axis_ae_ne
#print axioms sun_axis_endpoints

end SteklovOdd
