import TheEndOfRH.GL2AdjointMismatchImprovement.Spine.Core

/-!
# Two polynomial bounds for disagreement

BX04 and BX05 share a certificate for two cubics. All constants are
exact rationals in ℝ. No moment hypotheses enter these pointwise bounds.
-/

set_option autoImplicit false

noncomputable section
namespace GL2Improvement

def shortPoly (x y : ℝ) : ℝ :=
  54 * (139 - 38 * avg x y) * gap x y - (27 * prod x y - 68 * avg x y + 24) ^ 2

def bigB : ℝ := 250146083349675230 / 10 ^ 17
def bigC : ℝ := 86074027830551927 / 10 ^ 17
def bigH : ℝ := 390991797169776902 / 10 ^ 17
def bigK : ℝ := 597533575317138095 / 10 ^ 17

def sharpPoly (x y : ℝ) : ℝ :=
  2 * ((bigK - bigC) + (bigB - bigH) * avg x y) * gap x y -
    (prod x y - bigB * avg x y + bigC) ^ 2

def sharpMean : ℝ :=
  29313109079082918839110386089187482 / (2 * 10 ^ 34)

theorem sharpMean_pos : 0 < sharpMean := by
  norm_num [sharpMean]

private def cubic (A B C D t : ℝ) : ℝ :=
  A * t ^ 3 + B * t ^ 2 + C * t + D

/-- At a center z, the quadratic coefficient of the expansion is bounded
below by B + A * (l + 2 * z) on the half-line beginning at l. -/
private def CubicCheck (A B C D l z : ℝ) : Prop :=
  0 < B + A * (l + 2 * z) ∧
  (3 * A * z ^ 2 + 2 * B * z + C) ^ 2 ≤
    4 * (B + A * (l + 2 * z)) * cubic A B C D z

set_option maxHeartbeats 800000 in
private theorem cubic_nonneg {A B C D l z t : ℝ}
    (hc : CubicCheck A B C D l z) (hA : 0 ≤ A) (ht : l ≤ t) :
    0 ≤ cubic A B C D t := by
  let K := B + A * (l + 2 * z)
  let slope := 3 * A * z ^ 2 + 2 * B * z + C
  have hK : 0 < 4 * K := mul_pos (by norm_num) hc.1
  have hd : 0 ≤ 4 * K * cubic A B C D z - slope ^ 2 := sub_nonneg.mpr hc.2
  have hcert : 0 ≤ 4 * K * cubic A B C D t := by
    calc
      0 ≤ (2 * K * (t - z) + slope) ^ 2 +
          (4 * K * cubic A B C D z - slope ^ 2) +
          4 * K * A * (t - l) * (t - z) ^ 2 :=
        add_nonneg (add_nonneg (sq_nonneg _) hd)
          (mul_nonneg (mul_nonneg (mul_nonneg hK.le hA) (sub_nonneg.mpr ht))
            (sq_nonneg _))
      _ = 4 * K * cubic A B C D t := by
        dsimp [K, slope, cubic]
        ring
  by_contra! hneg
  exact (not_lt_of_ge hcert) (mul_neg_of_pos_of_neg hK hneg)

/-- The two checks correspond to h * a ≤ k and k ≤ h * a. The scale d
keeps the short certificate integral. -/
private def Certificate (d b c h k M z₀ z₁ : ℝ) : Prop :=
  0 ≤ d ∧ 0 < h ∧ 0 ≤ 2 * d * (h - b) ∧
  CubicCheck (2 * d * (h - b)) (b ^ 2 - 2 * d * (k - c))
    (-2 * b * c) (M + c ^ 2) 0 z₀ ∧
  CubicCheck (2 * d * (h - b)) (b ^ 2 - 2 * d * (k - c) - h ^ 2)
    (-2 * b * c + 2 * h * k) (M + c ^ 2 - k ^ 2) (k / h) z₁

set_option maxHeartbeats 800000 in
private theorem certified_le {d b c h k M z₀ z₁ : ℝ}
    (hc : Certificate d b c h k M z₀ z₁) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * d * ((k - c) + (b - h) * avg x y) * gap x y -
      (d * prod x y - b * avg x y + c) ^ 2 ≤ M * mismatch x y := by
  rcases hc with ⟨hd, hh, hA, hc₀, hc₁⟩
  by_cases e : x = y
  · subst y
    have hg : gap x x = 0 := by unfold gap avg prod; ring
    simpa [hg, mismatch] using
      (neg_nonpos.mpr (sq_nonneg (d * prod x x - b * avg x x + c)))
  rw [show mismatch x y = 1 by simp [mismatch, e], mul_one]
  apply sub_nonneg.mp
  rcases le_total (h * avg x y) k with hleft | hright
  · have ha : 0 ≤ avg x y := by
      unfold avg
      exact div_nonneg (add_nonneg hx hy) (by norm_num)
    have hp : 0 ≤ prod x y := mul_nonneg hx hy
    calc
      0 ≤ cubic (2 * d * (h - b)) (b ^ 2 - 2 * d * (k - c))
            (-2 * b * c) (M + c ^ 2) (avg x y) +
          (d * prod x y) ^ 2 + 2 * d * (k - h * avg x y) * prod x y :=
        add_nonneg (add_nonneg (cubic_nonneg hc₀ hA ha) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd)
            (sub_nonneg.mpr hleft)) hp)
      _ = _ := by unfold gap cubic; ring
  · have ha : k / h ≤ avg x y :=
      (div_le_iff₀ hh).mpr (by rw [mul_comm]; exact hright)
    calc
      0 ≤ cubic (2 * d * (h - b)) (b ^ 2 - 2 * d * (k - c) - h ^ 2)
            (-2 * b * c + 2 * h * k) (M + c ^ 2 - k ^ 2) (avg x y) +
          (d * prod x y - (h * avg x y - k)) ^ 2 :=
        add_nonneg (cubic_nonneg hc₁ hA ha) (sq_nonneg _)
      _ = _ := by unfold gap cubic; ring

private theorem shortCertificate :
    Certificate 27 68 24 106 163 4036 (4 / 3) (19 / 7) := by
  norm_num [Certificate, CubicCheck, cubic]

theorem short_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    shortPoly x y ≤ 4036 * mismatch x y := by
  calc
    shortPoly x y = 2 * 27 * ((163 - 24) + (68 - 106) * avg x y) * gap x y -
        (27 * prod x y - 68 * avg x y + 24) ^ 2 := by unfold shortPoly; ring
    _ ≤ _ := certified_le shortCertificate x y hx hy

set_option maxHeartbeats 2400000 in
private theorem sharpCertificate :
    Certificate 1 bigB bigC bigH bigK (sharpMean / bound)
      (1324679895 / 10 ^ 9) (2696416239 / 10 ^ 9) := by
  norm_num [Certificate, CubicCheck, cubic, bigB, bigC, bigH, bigK, sharpMean, bound]

theorem sharp_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    sharpPoly x y ≤ (sharpMean / bound) * mismatch x y := by
  simpa only [sharpPoly, mul_one, one_mul] using certified_le sharpCertificate x y hx hy

end GL2Improvement
end
