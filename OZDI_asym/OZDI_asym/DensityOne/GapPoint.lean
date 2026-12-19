import OZDI_asym.DensityOne.JetForm
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# A derivative sample in a gap

A repeated value gives a zero by Rolle. Otherwise the function is
strictly monotone on the interval, so both inner endpoints obey the
same bound as the outer endpoints. Apply the mean value theorem on
the smaller interval to keep the sample away from neighboring gaps.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym.DensityOne

theorem gap_point (f g : ℝ → ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    {a b d E : ℝ} (hdp : 0 < d) (hab : d ≤ b - a)
    (ha : |f a| ≤ E) (hb : |f b| ≤ E) :
    (∃ x ∈ Set.Ioo a b, g x = 0) ∨
      ∃ x ∈ Set.Ioo (a + d / 4) (b - d / 4), |g x| ≤ 4 * E / d := by
  by_cases hz : ∃ x ∈ Set.Ioo a b, g x = 0
  · exact Or.inl hz
  right
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hab' : a < b := by linarith only [hab, hdp]
  have hne (x y : ℝ) (hx : a ≤ x) (hy : y ≤ b) (hxy : x < y) : f x ≠ f y := by
    intro he
    obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_zero (f' := g)
      hxy hf.continuousOn he (fun z _ => hd z)
    exact hz ⟨c, ⟨lt_of_le_of_lt hx hc.1, lt_of_lt_of_le hc.2 hy⟩, hgc⟩
  have hi : Set.InjOn f (Set.Icc a b) := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim (hne x y hx.1 hy.2 h he)
    · exact h
    · exact False.elim (hne y x hy.1 hx.2 h he.symm)
  have hval (x : ℝ) (hx : a < x) (hy : x < b) : |f x| ≤ E := by
    have hxa : a ∈ Set.Icc a b := ⟨le_rfl, hab'.le⟩
    have hxb : b ∈ Set.Icc a b := ⟨hab'.le, le_rfl⟩
    have hxx : x ∈ Set.Icc a b := ⟨hx.le, hy.le⟩
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hab'.le hf.continuousOn hi with hm | hm
    · exact abs_le.mpr ⟨(abs_le.mp ha).1.trans (hm hxa hxx hx).le,
        (hm hxx hxb hy).le.trans (abs_le.mp hb).2⟩
    · exact abs_le.mpr ⟨(abs_le.mp hb).1.trans (hm hxx hxb hy).le,
        (hm hxa hxx hx).le.trans (abs_le.mp ha).2⟩
  let u := a + d / 4
  let v := b - d / 4
  have hu : a < u := by unfold u; linarith only [hdp]
  have hv : v < b := by unfold v; linarith only [hdp]
  have hgap : d / 2 ≤ v - u := by unfold u v; linarith only [hab]
  have huv : u < v := by linarith only [hgap, hdp]
  obtain ⟨x, hx, hg⟩ := exists_hasDerivAt_eq_slope f g huv hf.continuousOn (fun z _ => hd z)
  refine ⟨x, hx, ?_⟩
  have hfu := abs_le.mp (hval u hu (huv.trans hv))
  have hfv := abs_le.mp (hval v (hu.trans huv) hv)
  have hdiff : |f v - f u| ≤ 2 * E :=
    abs_le.mpr ⟨by linarith only [hfu.2, hfv.1], by linarith only [hfu.1, hfv.2]⟩
  rw [hg, abs_div, abs_of_pos (sub_pos.mpr huv)]
  apply (div_le_div_iff₀ (sub_pos.mpr huv) hdp).mpr
  refine (mul_le_mul_of_nonneg_right hdiff hdp.le).trans ?_
  have he : 0 ≤ E := (abs_nonneg _).trans ha
  calc
    2 * E * d = 4 * E * (d / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (by positivity)

end Secondgen.Admission.OZDIAsym.DensityOne

end
