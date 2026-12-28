import TheEndOfRH.GL2ScaledFailuresR12.Spine.Few

/-! Specialize (261) at the upper conductor. Enlarge the requested
cutoff r to r+1, so the division by the cutoff is always harmless. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter
open scoped Classical

variable {M X : Type*}

def Tail261 (D : Twists M X) (T : ℝ → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ U : ℝ in atTop, Threat T c U → ∀ l, D.atMod (upperR U) l →
      ∀ s : ℝ, 1 ≤ s →
        ((few D l (upperR U) s).card : ℝ) ≤
          C * (Real.exp (upperR U) / upperR U) *
            (Real.log U + s^2 * Real.log (2 + upperR U / s^2))

theorem upperR_log (U : ℝ) : Real.log U = 4000000 * Real.log (upperR U) := by
  unfold upperR powerChart logChart
  rw [Real.log_exp]
  ring

theorem upperR_bracket {U r : ℝ} (hR : 2 ≤ upperR U) (hr : 0 ≤ r) :
    Real.log U + (r+1)^2 * Real.log (2 + upperR U / (r+1)^2)
      ≤ 4000004 * (1 + r^2) * Real.log (upperR U) := by
  have hp : 0 < upperR U := by linarith
  have hl : 0 < Real.log (upperR U) := Real.log_pos (by linarith)
  have hs : 1 ≤ (r+1)^2 := one_le_pow₀ (by linarith)
  have hd : upperR U / (r+1)^2 ≤ upperR U := by
    apply (div_le_iff₀ (by linarith : 0 < (r+1)^2)).mpr
    simpa using mul_le_mul_of_nonneg_left hs hp.le
  have hg : Real.log (2 + upperR U / (r+1)^2) ≤ 2 * Real.log (upperR U) := by
    have ha : 2 + upperR U / (r+1)^2 ≤ (upperR U)^2 := by
      nlinarith only [hd, hR, sq_nonneg (upperR U - 2)]
    have hb := Real.log_le_log (by positivity) ha
    rw [Real.log_pow] at hb
    norm_num at hb
    exact hb
  have hf : (r+1)^2 ≤ 2 * (1+r^2) := by nlinarith only [sq_nonneg (r-1)]
  have he := (mul_le_mul_of_nonneg_left hg (sq_nonneg (r+1))).trans
    (mul_le_mul_of_nonneg_right hf (by positivity))
  rw [upperR_log U]
  linarith only [he, mul_nonneg (sq_nonneg r) hl.le]

theorem few_of_tail {D : Twists M X} {T : ℝ → ℝ} (hu : Tail261 D T) :
    Few263 D T := by
  intro c hc
  obtain ⟨C, hC, hb⟩ := hu c hc
  refine ⟨4000004 * C, by positivity, ?_⟩
  have hlim : Tendsto upperR atTop atTop :=
    powerChart_limit (rate := 1 / 4000000) (by norm_num)
  filter_upwards [hb, hlim.eventually (eventually_ge_atTop (2 : ℝ))] with U hU hR
  intro hth l hl r hr
  have hp : 0 < upperR U := by linarith
  have hs : few D l (upperR U) r ⊆ few D l (upperR U) (r+1) := by
    intro x hx
    obtain ⟨hm, hh, hn⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hm, hh, hn.trans (by linarith)⟩
  refine (Nat.cast_le.mpr (Finset.card_le_card hs) :
    ((few D l (upperR U) r).card : ℝ) ≤ ((few D l (upperR U) (r+1)).card : ℝ)).trans ?_
  refine (hU hth l hl (r+1) (by linarith)).trans ?_
  calc
    _ ≤ C * (Real.exp (upperR U) / upperR U) *
        (4000004 * (1 + r^2) * Real.log (upperR U)) :=
      mul_le_mul_of_nonneg_left (upperR_bracket hR hr) (by positivity)
    _ = _ := by ring

end R07GL2.Scaled.R12
end
