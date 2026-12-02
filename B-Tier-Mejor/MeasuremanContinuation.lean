import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

open MeasureTheory Set

namespace Measureman

/-- A continuous inverse Fourier norm cannot cross the bootstrap threshold
when the energy inequality bounds it by its initial value up to any time
on which the threshold holds. -/
theorem inverseNorm_le_initial {A : ℝ → ℝ} {T threshold : ℝ}
    (hA : ContinuousOn A (Icc 0 T))
    (hsmall : A 0 < threshold)
    (hbound : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, A s ≤ threshold) → A t ≤ A 0) :
    ∀ t ∈ Icc 0 T, A t ≤ A 0 := by
  have hits (t : ℝ) (ht : t ∈ Icc 0 T) (hcross : threshold ≤ A t) :
      ∃ s ∈ Icc 0 t, A s = threshold :=
    intermediate_value_Icc ht.1 (hA.mono fun _ hs => ⟨hs.1, hs.2.trans ht.2⟩)
      ⟨hsmall.le, hcross⟩
  have hbelow (t : ℝ) (ht : t ∈ Icc 0 T) : A t < threshold := by
    by_contra! hcross
    let level := Icc (0 : ℝ) T ∩ A ⁻¹' ({threshold} : Set ℝ)
    have hclosed : IsClosed level :=
      hA.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hc : IsCompact level :=
      isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
    obtain ⟨u, hu, heq⟩ := hits t ht hcross
    have hne : level.Nonempty := ⟨u, ⟨⟨hu.1, hu.2.trans ht.2⟩, heq⟩⟩
    obtain ⟨first, hfirst⟩ := hc.exists_isLeast hne
    have hmem : first ∈ Icc 0 T := hfirst.1.1
    have hlevel : A first = threshold := hfirst.1.2
    have hsafe (s : ℝ) (hs : s ∈ Icc 0 first) : A s ≤ threshold := by
      by_contra! habove
      obtain ⟨v, hv, hva⟩ := hits s ⟨hs.1, hs.2.trans hmem.2⟩ habove.le
      have hvfirst : first ≤ v :=
        hfirst.2 ⟨⟨hv.1, hv.2.trans (hs.2.trans hmem.2)⟩, hva⟩
      have hsf : s = first := le_antisymm hs.2 (hvfirst.trans hv.2)
      exact (ne_of_gt habove) (hsf ▸ hlevel)
    exact (not_le_of_gt hsmall) (hlevel ▸ hbound first hmem hsafe)
  intro t ht
  exact hbound t ht fun s hs => (hbelow s ⟨hs.1, hs.2.trans ht.2⟩).le

/-- The Duhamel energy inequality and pointwise Fourier interpolation
imply the uniform inverse-norm and integrated dissipation bound. -/
theorem inverseNorm_dissipation {A B D : ℝ → ℝ} {T viscosity C : ℝ}
    (hA : ContinuousOn A (Icc 0 T)) (hC : 0 ≤ C)
    (hsmall : C * A 0 < viscosity)
    (hD : ∀ s ∈ Icc 0 T, 0 ≤ D s)
    (hinterp : ∀ s ∈ Icc 0 T, B s ^ 2 ≤ A s * D s)
    (hDint : ∀ t ∈ Icc 0 T, IntervalIntegrable D volume 0 t)
    (hBint : ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s => B s ^ 2) volume 0 t)
    (henergy : ∀ t ∈ Icc 0 T,
      A t + viscosity * (∫ s in 0..t, D s) ≤ A 0 + C * (∫ s in 0..t, B s ^ 2)) :
    ∀ t ∈ Icc 0 T, A t + (viscosity - C * A 0) * (∫ s in 0..t, D s) ≤ A 0 := by
  let threshold := A 0 + (viscosity - C * A 0) / (2 * (C + 1))
  have hden : 0 < 2 * (C + 1) := by linarith
  have hdifference : 0 < viscosity - C * A 0 := sub_pos.mpr hsmall
  have hthreshold : A 0 < threshold :=
    lt_add_of_pos_right _ (div_pos hdifference hden)
  have hcThreshold : C * threshold ≤ viscosity := by
    have hcfrac : C * ((viscosity - C * A 0) / (2 * (C + 1))) ≤
        viscosity - C * A 0 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hden).mpr
      rw [mul_comm (viscosity - C * A 0)]
      exact
        (mul_le_mul_of_nonneg_right (by linarith) hdifference.le)
    dsimp [threshold]
    rw [mul_add]
    linarith
  have bound (t : ℝ) (ht : t ∈ Icc 0 T) (M : ℝ) (hM : ∀ s ∈ Icc 0 t, A s ≤ M) :
      A t + (viscosity - C * M) * (∫ s in 0..t, D s) ≤ A 0 := by
    have hint : (∫ s in 0..t, B s ^ 2) ≤ M * (∫ s in 0..t, D s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on ht.1 (hBint t ht) ((hDint t ht).const_mul M)
        fun s hs => (hinterp s ⟨hs.1, hs.2.trans ht.2⟩).trans
          (mul_le_mul_of_nonneg_right (hM s hs) (hD s ⟨hs.1, hs.2.trans ht.2⟩))
    have hmul := mul_le_mul_of_nonneg_left hint hC
    have hineq := henergy t ht
    nlinarith only [hineq, hmul]
  have hA0 := inverseNorm_le_initial hA hthreshold fun t ht hbelow => by
    have hnonneg : 0 ≤ ∫ s in 0..t, D s :=
      intervalIntegral.integral_nonneg ht.1 fun s hs => hD s ⟨hs.1, hs.2.trans ht.2⟩
    have habsorb := bound t ht threshold hbelow
    linarith [mul_nonneg (sub_nonneg.mpr hcThreshold) hnonneg]
  exact fun t ht => bound t ht (A 0) fun s hs => hA0 s ⟨hs.1, hs.2.trans ht.2⟩

end Measureman

#print axioms Measureman.inverseNorm_le_initial
#print axioms Measureman.inverseNorm_dissipation
