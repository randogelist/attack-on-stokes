import Spine.HalfTrace

/-! A centered estimate for finite cosine polynomials transfers without
loss to any continuous trace with bounded projected energies. -/

namespace SteklovOdd

open Set Filter OMA.S_disk_minimization_conjecture_odd_stecklov_neumann

theorem halfTransfer {f w : ℝ → ℝ} {t M : ℝ} (hw : HalfWeight w t)
    (hf : Continuous f) (hz : (∫ x in (0 : ℝ)..Real.pi, w x * f x) = 0)
    (h : ∀ N : ℕ, ∃ d : ℝ, halfMass w (fun x => halfSeries (halfCoeff f) N x - d) ≤ M) :
    halfMass w f ≤ M := by
  have hs (s : ℝ) (hs : 0 < s) : halfMass w f ≤ (1+s)*M := by
    apply le_of_not_gt
    intro hlt
    have hp := sub_pos.mpr (mul_lt_mul_of_pos_left hlt hs)
    have hden := add_pos zero_lt_one hs
    obtain ⟨N, hN⟩ := halfProjection_close hf (div_pos (half_pos hp) hden)
    obtain ⟨d, hd⟩ := h N
    have he := hw.centered_estimate hf (continuous_halfSeries (halfCoeff f) N)
      hz (halfAverage f) d hs
    have hn := (le_div_iff₀ hden).mp hN
    have hd' := mul_le_mul_of_nonneg_left hd (mul_pos hden hs).le
    linarith only [hn, hd', he, hp]
  have hc : Continuous (fun s : ℝ => (1+s)*M) :=
    (continuous_const.add continuous_id).mul continuous_const
  have hl := hc.continuousWithinAt (x := 0) (s := Ioi 0)
  have he : halfMass w f ≤ (1 + (0 : ℝ)) * M :=
    ge_of_tendsto hl (eventually_mem_nhdsWithin.mono fun s hpos => hs s hpos)
  simpa only [add_zero, one_mul] using he

theorem halfTrace_bound {w : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (hw : HalfWeight w t) (hest : HalfEstimate w t) (p : TrigPoly)
    {a b : ℝ} (hab : a < b)
    (hz : (∫ x in (0 : ℝ)..Real.pi, w x * trigEval p (a + (b-a)/Real.pi * x)) = 0) :
    halfMass w (fun x => trigEval p (a + (b-a)/Real.pi * x)) ≤
      oddCosRecip t * ∫ y in a..b, angularEnergy p y := by
  have hf : Continuous (fun x => trigEval p (a + (b-a)/Real.pi * x)) :=
    (analyticOnNhd_trigEval p).continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))
  have hp : 0 ≤ oddCosRecip t := by
    rcases ht.2.lt_or_eq with h | h
    · exact (oddCosRecip_bounds ⟨ht.1, h⟩).1.le
    · rw [h, oddCosRecip_one]
      exact zero_le_one
  apply halfTransfer hw hf hz
  intro N
  obtain ⟨d, hd⟩ := hest (halfCoeff (fun x => trigEval p (a + (b-a)/Real.pi * x))) N
  exact ⟨d, hd.trans (mul_le_mul_of_nonneg_left (halfTrace_sector p hab N) hp)⟩

end SteklovOdd
