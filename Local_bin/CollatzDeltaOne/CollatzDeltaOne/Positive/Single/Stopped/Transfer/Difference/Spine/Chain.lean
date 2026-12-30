import CollatzDeltaOne.Positive.Single.Stopped.Transfer.Difference.Spine.Segment

/-!
Each successive group corrects the residual difference through another
chunk of ternary positions. The earlier groups occupy the upper
exponent intervals, preserving strict descent at every join.
-/
namespace CollatzDeltaOne.Positive.Single.Steering

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem chainDiff {chunk rankLen H : ℕ}
    (step : ∀ {t k f : ℕ} {z : ℤ}, t ≤ rankLen → 1 ≤ k → k ≤ 68 →
      (3:ℤ)^(rankLen+k*chunk) ∣ z →
      ∃ a b : ℤ, Segment t 12288 f (f+H) a ∧ Segment t 12288 f (f+H) b ∧
        a-b ≡ z [ZMOD (3:ℤ)^(rankLen+(k+1)*chunk)])
    {t f : ℕ} (ht : t+68*12288 ≤ rankLen) {z : ℤ}
    (hz : (3:ℤ)^(rankLen+chunk) ∣ z) :
    ∃ a b : ℤ, Segment t (68*12288) f (f+68*H) a ∧
      Segment t (68*12288) f (f+68*H) b ∧
      a-b ≡ z [ZMOD (3:ℤ)^(rankLen+69*chunk)] := by
  have build (n : ℕ) : n ≤ 68 → ∀ e : ℕ,
      ∃ a b : ℤ, Segment t (n*12288) e (e+n*H) a ∧
        Segment t (n*12288) e (e+n*H) b ∧
        a-b ≡ z [ZMOD (3:ℤ)^(rankLen+(n+1)*chunk)] := by
    induction n with
    | zero =>
      intro _ e
      obtain ⟨a, ha⟩ := plain (t := t) (n := 0) (lo := e) (hi := e) (by simp)
      simp only [Nat.zero_mul, Nat.add_zero]
      refine ⟨a, a, ha, ha, ?_⟩
      simp only [Int.modEq_iff_dvd, sub_self, sub_zero, Nat.zero_add, Nat.one_mul]
      exact hz
    | succ n ih =>
      intro hn e
      obtain ⟨a, b, ha, hb, hab⟩ := ih (by omega) (e+H)
      have hres : (3:ℤ)^(rankLen+(n+1)*chunk) ∣ z-(a-b) :=
        Int.modEq_iff_dvd.mp hab
      have hpos : t+n*12288 ≤ rankLen := by omega
      obtain ⟨c, d, hc, hd, hcd⟩ :=
        step (t := t+n*12288) (k := n+1) (f := e) (z := z-(a-b))
          hpos (by omega) hn hres
      have h₁ : e ≤ e+H := Nat.le_add_right _ _
      have h₂ : e+H ≤ e+H+n*H := Nat.le_add_right _ _
      have hend : e+n.succ*H = e+H+n*H := by rw [Nat.succ_mul]; omega
      rw [Nat.succ_mul n 12288, hend]
      refine ⟨a+c, b+d, ha.join hc h₁ h₂, hb.join hd h₁ h₂, ?_⟩
      rw [Int.modEq_iff_dvd, show z-(a+c-(b+d)) = z-(a-b)-(c-d) by ring]
      exact Int.modEq_iff_dvd.mp hcd
  exact build 68 le_rfl f

end CollatzDeltaOne.Positive.Single.Steering
