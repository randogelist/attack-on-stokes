import QQRH_PartB.Spine.Enclosure

namespace QQRHPrimeRootArithmetic.PartB.Enclosure
noncomputable section

open Filter Topology

variable {f : ℕ → Option Bounds} {x : ℝ} {s : ℕ}

private theorem trial_of_some (s : ℕ) {j : ℕ} {a : Bounds}
    (hf : f (2 ^ j) = some a) :
    trial s f j = (if a.hi - a.lo ≤ 1 / (s : ℚ) then
      some ⌊(s : ℚ) * (a.lo + a.hi) / 2 + 1 / 2⌋ else none) := by
  unfold trial
  rw [hf] <;> rfl

theorem Tracks.succeeds (h : Tracks f x) (hs : 0 < s) : Enclosure.succeeds s f := by
  obtain ⟨a, ha, hlo, hhi⟩ := h.converges
  have he : ∀ᶠ l in atTop, ((a l).hi : ℝ) - ((a l).lo : ℝ) < 1 / (s : ℝ) :=
    (hhi.sub hlo).eventually (gt_mem_nhds (by rw [sub_self]; positivity))
  obtain ⟨j, hj⟩ := eventually_atTop.1 (ha.and he)
  obtain ⟨hf, hw⟩ := hj (2 ^ j) (Nat.lt_two_pow_self.le)
  have hwq : (a (2 ^ j)).hi - (a (2 ^ j)).lo ≤ 1 / (s : ℚ) := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact hw.le
  refine ⟨j, ?_⟩
  rw [trial_of_some s hf, if_pos hwq] <;> rfl

private theorem floor_error (a : Bounds) (ha : Encloses a x)
    (hs : 0 < s) (hw : a.hi - a.lo ≤ 1 / (s : ℚ)) :
    |(⌊(s : ℚ) * (a.lo + a.hi) / 2 + 1 / 2⌋ : ℝ) - (s : ℝ) * x| ≤ 1 := by
  let r : ℚ := (s : ℚ) * (a.lo + a.hi) / 2 + 1 / 2
  have h₁ := (Rat.cast_le (K := ℝ)).mpr (Int.floor_le r)
  have h₂ := (Rat.cast_lt (K := ℝ)).mpr (Int.lt_floor_add_one r)
  simp only [Rat.cast_intCast, Rat.cast_add, Rat.cast_one] at h₁ h₂
  have hr : (r : ℝ) = (s : ℝ) * ((a.lo : ℝ) + (a.hi : ℝ)) / 2 + 1 / 2 := by
    unfold r
    push_cast <;> rfl
  have hs' : 0 < (s : ℝ) := by exact_mod_cast hs
  have hw' := (Rat.cast_le (K := ℝ)).mpr hw
  push_cast at hw'
  have hw'' := (le_div_iff₀ hs').mp hw'
  have hl := mul_le_mul_of_nonneg_left ha.1 hs'.le
  have hu := mul_le_mul_of_nonneg_left ha.2 hs'.le
  change |(⌊r⌋ : ℝ) - (s : ℝ) * x| ≤ 1
  rw [hr] at h₁ h₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Tracks.accurate (h : Tracks f x) (hs : 0 < s) :
    QQRHPrimeRootArithmetic.PartB.accurate s f x := by
  have hok := h.succeeds hs
  refine ⟨hok, ?_⟩
  obtain ⟨j, hj, _⟩ := rounded_first s f hok
  cases hef : f (2 ^ j) with
  | none => simp [trial, hef] at hj
  | some a =>
    rw [trial_of_some s hef] at hj
    by_cases hw : a.hi - a.lo ≤ 1 / (s : ℚ)
    · rw [if_pos hw] at hj
      have heq := Option.some.inj hj
      rw [← heq]
      exact floor_error a (h.sound (2 ^ j) (by positivity) a hef) hs hw
    · rw [if_neg hw] at hj
      cases hj

end
end QQRHPrimeRootArithmetic.PartB.Enclosure
