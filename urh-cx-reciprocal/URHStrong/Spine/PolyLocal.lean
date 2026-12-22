import URHStrong.Spine.PolyEndpoint

/-! Move the evaluation point to an endpoint by a one-sided affine change.
The reflected interval stays in [0,1/2], and t ≤ 8y controls the weight. -/
set_option autoImplicit false
noncomputable section
namespace URHStrong.Weighted
open Finset MeasureTheory

private theorem segment (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2))
    (F : ℝ → ℝ) (hf : Continuous F) (hp : ∀ y, 0 ≤ F y) :
    ∃ c : ℝ,
      (∀ t ∈ Set.Icc (0:ℝ) 1, x+c*t ∈ Set.Icc (0:ℝ) (1/2) ∧ t ≤ 8*(x+c*t)) ∧
      (∫ t in (0:ℝ)..1, F (x+c*t)) ≤ 8 * ∫ t in (0:ℝ)..1, F t := by
  have sub (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      (∫ y in a..b, F y) ≤ ∫ y in (0:ℝ)..1, F y :=
    intervalIntegral.integral_mono_interval ha hab hb
      (Filter.Eventually.of_forall hp) (hf.intervalIntegrable _ _)
  obtain ⟨hl,hu⟩ := hx
  by_cases h : x ≤ 1/4
  · refine ⟨1/8, ?_, ?_⟩
    · rintro t ⟨ht,ht'⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · rw [intervalIntegral.integral_comp_add_mul F (by norm_num : (1:ℝ)/8 ≠ 0) x,
        mul_zero, add_zero, mul_one, smul_eq_mul, show ((1:ℝ)/8)⁻¹ = 8 by norm_num]
      exact mul_le_mul_of_nonneg_left
        (sub x (x+1/8) hl (by linarith) (by linarith)) (by norm_num)
  · refine ⟨-(1/8), ?_, ?_⟩
    · rintro t ⟨ht,ht'⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    · simp only [neg_mul, ← sub_eq_add_neg]
      rw [intervalIntegral.integral_comp_sub_mul F (by norm_num : (1:ℝ)/8 ≠ 0) x,
        mul_zero, sub_zero, mul_one, smul_eq_mul, show ((1:ℝ)/8)⁻¹ = 8 by norm_num]
      exact mul_le_mul_of_nonneg_left
        (sub (x-1/8) x (by linarith) (by linarith) (by linarith)) (by norm_num)

private theorem local_square (t y a b E : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hy : t ≤ 8*y) (he : |b-a| ≤ 2*E) :
    t^10 * a^2 ≤ (2*8^10) * (y^10 * b^2) + 8*E^2 := by
  have ht1 : t^10 ≤ (1:ℝ) := pow_le_one₀ ht.1 ht.2
  have hty := pow_le_pow_left₀ ht.1 hy 10
  have hs : (b-a)^2 ≤ (2*E)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) he 2
  have ha : a^2 ≤ 2*b^2 + 8*E^2 := by
    nlinarith only [hs, sq_nonneg (2*b-a)]
  calc
    _ ≤ t^10 * (2*b^2 + 8*E^2) := mul_le_mul_of_nonneg_left ha (pow_nonneg ht.1 _)
    _ = t^10 * (2*b^2) + t^10 * (8*E^2) := by ring
    _ ≤ (8*y)^10 * (2*b^2) + 1 * (8*E^2) := add_le_add
      (mul_le_mul_of_nonneg_right hty (by positivity))
      (mul_le_mul_of_nonneg_right ht1 (by positivity))
    _ = _ := by ring

private theorem local_mass (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    (E : ℝ) (htail : ∀ y ∈ Set.Icc (0:ℝ) (1/2), |p y-q y| ≤ 2*E)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2)) :
    ∃ c : ℝ, mass (fun t => q (x+c*t)) ≤ (2*8^11) * mass p + 8*E^2 := by
  let F (y : ℝ) := y^10 * (p y)^2
  have hf : Continuous F := by unfold F; fun_prop
  have hn : ∀ y, 0 ≤ F y := fun y => by unfold F; positivity
  obtain ⟨c,hc,hi⟩ := segment x hx F hf hn
  have h₁ : Continuous (fun t : ℝ => t^10 * (q (x+c*t))^2) := by fun_prop
  have h₂ : Continuous (fun t : ℝ => (2*8^10) * F (x+c*t)) := by fun_prop
  have h₃ : Continuous (fun _t : ℝ => 8*E^2) := continuous_const
  refine ⟨c, ?_⟩
  calc
    _ ≤ ∫ t in (0:ℝ)..1, (2*8^10) * F (x+c*t) + 8*E^2 := by
      unfold mass
      apply intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1 by norm_num)
        (h₁.intervalIntegrable _ _) ((h₂.add h₃).intervalIntegrable _ _)
      intro t ht
      exact local_square t (x+c*t) (q (x+c*t)) (p (x+c*t)) E ht
        (hc t ht).2 (htail _ (hc t ht).1)
    _ = (2*8^10) * (∫ t in (0:ℝ)..1, F (x+c*t)) + 8*E^2 := by
      rw [intervalIntegral.integral_add (h₂.intervalIntegrable _ _) (h₃.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero, one_mul]
    _ ≤ (2*8^10) * (8 * mass p) + 8*E^2 :=
      add_le_add (mul_le_mul_of_nonneg_left hi (by norm_num)) le_rfl
    _ = _ := by ring

/-- The estimate only needs a polynomial approximation q on [0,1/2].
Its degree constraint is given by the coefficients after an affine change. -/
theorem nearby (d : ℕ) (hd : 4 ≤ d)
    (p q : ℝ → ℝ) (hp : Continuous p) (hq : Continuous q)
    (E : ℝ) (hE : 0 ≤ E)
    (htail : ∀ y ∈ Set.Icc (0:ℝ) (1/2), |p y-q y| ≤ 2*E)
    (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) (1/2))
    (hdeg : ∀ c : ℝ, ∃ a : ℕ → ℝ, eval d a = fun t => q (x+c*t)) :
    |p x| ≤ 256 * (d:ℝ)^11 * (Real.sqrt (mass p) + E) := by
  obtain ⟨c,hc⟩ := local_mass p q hp hq E htail x hx
  obtain ⟨a,ha⟩ := hdeg c
  have hw := mass_nonneg p
  have hs : Real.sqrt (mass (fun t => q (x+c*t))) ≤
      262144 * (Real.sqrt (mass p) + E) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, hc.trans ?_⟩
    nlinarith only [Real.sq_sqrt hw, hw, sq_nonneg E, mul_nonneg (Real.sqrt_nonneg (mass p)) hE]
  have hq0 := endpoint d hd a
  rw [ha] at hq0
  simp only [mul_zero, add_zero] at hq0
  have hqx : |q x| ≤ 128 * (d:ℝ)^11 * (Real.sqrt (mass p) + E) := by
    calc
      _ ≤ _ := hq0
      _ ≤ ((d:ℝ)^11 / 2048) * (262144 * (Real.sqrt (mass p) + E)) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by ring
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
  have he : E ≤ (d:ℝ)^11 * (Real.sqrt (mass p) + E) := by
    calc
      E ≤ Real.sqrt (mass p) + E := le_add_of_nonneg_left (Real.sqrt_nonneg _)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hd')
  have htri : |p x| ≤ |p x-q x| + |q x| := by
    simpa only [sub_add_cancel] using abs_add_le (p x-q x) (q x)
  linarith only [htri, hqx, htail x hx, he, hE]

end URHStrong.Weighted
end
