import CollatzDeltaOne.PotentialImprovement.Spine.Scalar

namespace CollatzDeltaOne.PotentialImprovement

theorem directedTangent (d D b s c g : ℝ)
    (hd : 0 ≤ d) (hdD : d ≤ D)
    (hb : 0 ≤ b) (hbs : b ≤ s)
    (hc : 0 ≤ c) (hcg : c ≤ g) :
    d * b + d^2 * c / 2 ≤ D * s + D^2 * g / 2 := by
  have hD : 0 ≤ D := hd.trans hdD
  have h₁ := mul_le_mul hdD hbs hb hD
  have h₂ : d^2 ≤ D^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdD) (add_nonneg hD hd)]
  have h₃ := mul_le_mul h₂ hcg hc (sq_nonneg D)
  linarith

def integerLower (P d b c : ℕ) : ℕ :=
  d * b / P + d^2 * c / (2 * P^2)

theorem natDivLower (a b : ℕ) (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  apply (le_div_iff₀ hp).2
  exact_mod_cast Nat.div_mul_le_self a b

theorem integerLower_sound (P d b c : ℕ) (hP : 0 < P) :
    (integerLower P d b c : ℝ) / P ≤
      ((d : ℝ) / P) * ((b : ℝ) / P) +
      ((d : ℝ) / P)^2 * ((c : ℝ) / P) / 2 := by
  have h₁ := natDivLower (d * b) P hP
  have h₂ := natDivLower (d^2 * c) (2 * P^2) (by positivity)
  have hp : (0 : ℝ) < P := by exact_mod_cast hP
  unfold integerLower
  push_cast at h₁ h₂ ⊢
  calc
    _ ≤ (((d : ℝ) * b) / P +
        ((d : ℝ)^2 * c) / (2 * (P : ℝ)^2)) / P :=
      div_le_div_of_nonneg_right (add_le_add h₁ h₂) hp.le
    _ = _ := by field_simp <;> ring

theorem localCertificate (P d b c : ℕ) (D s g : ℝ)
    (hP : 0 < P) (hd : (d : ℝ) / P ≤ D)
    (hb : (b : ℝ) / P ≤ s) (hc : (c : ℝ) / P ≤ g) :
    (integerLower P d b c : ℝ) / P ≤ D * s + D^2 * g / 2 := by
  exact (integerLower_sound P d b c hP).trans
    (directedTangent _ _ _ _ _ _ (by positivity) hd
      (by positivity) hb (by positivity) hc)

theorem globalCertificate {ι : Type*} (S : Finset ι)
    (P : ℕ) (d b c : ι → ℕ) (D s g : ι → ℝ)
    (hP : 0 < P)
    (hd : ∀ i ∈ S, (d i : ℝ) / P ≤ D i)
    (hb : ∀ i ∈ S, (b i : ℝ) / P ≤ s i)
    (hc : ∀ i ∈ S, (c i : ℝ) / P ≤ g i) :
    (∑ i ∈ S, (integerLower P (d i) (b i) (c i) : ℝ) / P) ≤
      ∑ i ∈ S, (D i * s i + D i ^ 2 * g i / 2) := by
  apply Finset.sum_le_sum
  intro i hi
  exact localCertificate P (d i) (b i) (c i) (D i) (s i) (g i)
    hP (hd i hi) (hb i hi) (hc i hi)

end CollatzDeltaOne.PotentialImprovement
