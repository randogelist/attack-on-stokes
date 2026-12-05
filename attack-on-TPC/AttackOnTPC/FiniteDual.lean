import LanglandsAssembly.AHVRPNTSharpCutoffDuality

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped CompactlySupported BigOperators
open LanglandsAssembly.AHVRPNTSharpCutoff

namespace AttackOnTPC.FiniteDual

abbrev Test := C_c(ℝ, ℝ)

def moment (f : Test) (w : ℝ) : ℝ :=
  ∫ t : ℝ, f t * Real.cos (t * w)

theorem moment_integrable (f : Test) (w : ℝ) :
    Integrable (fun t : ℝ => f t * Real.cos (t * w)) :=
  (f.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right

private theorem shifted_cos_integrable (f : Test) (w h : ℝ) :
    Integrable (fun t : ℝ => f t * Real.cos ((t - h) * w)) :=
  (f.continuous.mul (by fun_prop)).integrable_of_hasCompactSupport
    f.hasCompactSupport.mul_right

theorem moment_add (f g : Test) (w : ℝ) :
    moment (f + g) w = moment f w + moment g w := by
  simp only [moment, CompactlySupportedContinuousMap.add_apply, add_mul]
  exact integral_add (moment_integrable f w) (moment_integrable g w)

theorem moment_sub (f g : Test) (w : ℝ) :
    moment (f - g) w = moment f w - moment g w := by
  simp only [moment, CompactlySupportedContinuousMap.sub_apply, sub_mul]
  exact integral_sub (moment_integrable f w) (moment_integrable g w)

theorem moment_smul (c : ℝ) (f : Test) (w : ℝ) :
    moment (c • f) w = c * moment f w := by
  simp only [moment, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul,
    mul_assoc, integral_const_mul]

def shift (f : Test) (h : ℝ) : Test :=
  f.comp (Homeomorph.addRight h).toCocompactMap

theorem shift_apply (f : Test) (h t : ℝ) :
    shift f h t = f (t + h) := rfl

theorem moment_shift (f : Test) (h w : ℝ) :
    moment (shift f h) w = ∫ t : ℝ, f t * Real.cos ((t - h) * w) := by
  simp only [moment, shift_apply]
  simpa only [add_sub_cancel_right] using
    (integral_add_right_eq_self (μ := volume)
      (fun t : ℝ => f t * Real.cos ((t - h) * w)) h)

def kill (f : Test) (h b : ℝ) : Test :=
  shift f h + shift f (-h) - (2 * Real.cos (h * b)) • f

theorem moment_kill (f : Test) (h b w : ℝ) :
    moment (kill f h b) w =
      (2 * (Real.cos (h * w) - Real.cos (h * b))) * moment f w := by
  simp only [kill, moment_sub, moment_add, moment_shift, moment_smul]
  have he :
      (∫ t : ℝ, f t * Real.cos ((t - h) * w)) +
        (∫ t : ℝ, f t * Real.cos ((t - -h) * w)) =
          (2 * Real.cos (h * w)) * moment f w := by
    rw [← integral_add (shifted_cos_integrable f w h)
      (shifted_cos_integrable f w (-h))]
    rw [show (fun t : ℝ => f t * Real.cos ((t - h) * w) +
        f t * Real.cos ((t - -h) * w)) =
      (fun t : ℝ => (2 * Real.cos (h * w)) * (f t * Real.cos (t * w))) by
        funext t
        rw [show (t - h) * w = t * w - h * w by ring,
          show (t - -h) * w = t * w + h * w by ring,
          Real.cos_sub, Real.cos_add]
        ring]
    rw [integral_const_mul] <;> rfl
  rw [he] <;> ring

private def seed (w : ℝ) : Test :=
  ⟨⟨fun t => compactCutoff 0 t * Real.cos (t * w),
    (compactCutoff 0).continuous.mul (by fun_prop)⟩,
    (compactCutoff 0).hasCompactSupport.mul_right⟩

private theorem seed_pos (w : ℝ) : 0 < moment (seed w) w := by
  unfold moment
  apply integral_pos_of_integrable_nonneg_nonzero (x := (0 : ℝ))
  · exact (seed w).continuous.mul (by fun_prop)
  · exact moment_integrable (seed w) w
  · intro t
    change 0 ≤ compactCutoff 0 t * Real.cos (t * w) * Real.cos (t * w)
    rw [mul_assoc, ← pow_two]
    exact mul_nonneg (compactCutoff_nonneg 0 t) (sq_nonneg _)
  · change compactCutoff 0 0 * Real.cos (0 * w) * Real.cos (0 * w) ≠ 0
    rw [compactCutoff_eq_one 0 0 (by simp)] <;> simp

private theorem exists_separating_shift {w b : ℝ}
    (hw : 0 ≤ w) (hb : 0 ≤ b) (hne : w ≠ b) :
    ∃ h : ℝ, Real.cos (h * w) ≠ Real.cos (h * b) := by
  let h : ℝ := Real.pi / (1 + w + b)
  have hd : 0 < 1 + w + b := by linarith
  have hh : 0 < h := div_pos Real.pi_pos hd
  have hbound (x : ℝ) (hx : x ≤ 1 + w + b) : h * x ≤ Real.pi := by
    dsimp [h]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hd).2 (mul_le_mul_of_nonneg_left hx Real.pi_pos.le)
  refine ⟨h, ?_⟩
  intro heq
  have hEq : h * w = h * b :=
    Real.injOn_cos
      ⟨mul_nonneg hh.le hw, hbound w (by linarith)⟩
      ⟨mul_nonneg hh.le hb, hbound b (by linarith)⟩ heq
  exact hne (mul_left_cancel₀ hh.ne' hEq)

/-- Exact compactly supported interpolation on any finite nonnegative
frequency set. The witness is constructed by successive translation
annihilators and scalar normalizations. No prime data enters the proof. -/
theorem exists_cosine_dual (w : ℝ) (hw : 0 ≤ w) :
    ∀ s : Finset ℝ, w ∉ s → (∀ b ∈ s, 0 ≤ b) →
      ∃ f : Test, moment f w = 1 ∧ ∀ b ∈ s, moment f b = 0 := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    refine ⟨(moment (seed w) w)⁻¹ • seed w, ?_, ?_⟩
    · rw [moment_smul, inv_mul_cancel₀ (seed_pos w).ne']
    · simp
  | @insert b s hb ih =>
    intro hnot hpos
    have hne : w ≠ b := by
      intro heq
      apply hnot
      simp [heq]
    have hnotS : w ∉ s := fun hs => hnot (Finset.mem_insert.mpr (Or.inr hs))
    obtain ⟨f, hf, hz⟩ := ih hnotS
      (fun a ha => hpos a (Finset.mem_insert.mpr (Or.inr ha)))
    obtain ⟨h, hsep⟩ := exists_separating_shift hw
      (hpos b (Finset.mem_insert_self _ _)) hne
    let c : ℝ := 2 * (Real.cos (h * w) - Real.cos (h * b))
    have hc : c ≠ 0 := by
      intro hzero
      apply hsep
      dsimp [c] at hzero
      linarith
    refine ⟨c⁻¹ • kill f h b, ?_, ?_⟩
    · rw [moment_smul, moment_kill, hf, mul_one]
      exact inv_mul_cancel₀ hc
    · intro a ha
      rcases Finset.mem_insert.mp ha with heq | ha
      · subst a
        simp [moment_smul, moment_kill]
      · simp [moment_smul, moment_kill, hz a ha]

theorem exists_log_dual (X n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X) :
    ∃ f : Test, ∀ m : ℕ, 2 ≤ m → m ≤ X →
      moment f (Real.log (m : ℝ)) = if m = n then 1 else 0 := by
  classical
  let s := ((Finset.Icc 2 X).erase n).image (fun m : ℕ => Real.log (m : ℝ))
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hnot : Real.log (n : ℝ) ∉ s := by
    intro h
    obtain ⟨m, hm, he⟩ := Finset.mem_image.mp h
    have hm2 := (Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2).1
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hcast : (m : ℝ) = (n : ℝ) := Real.log_injOn_pos hmpos hnpos he
    exact (Finset.mem_erase.mp hm).1 (by exact_mod_cast hcast)
  have hpos : ∀ b ∈ s, 0 ≤ b := by
    intro b hb
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hb
    have hm2 := (Finset.mem_Icc.mp (Finset.mem_erase.mp hm).2).1
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  obtain ⟨f, hf, hz⟩ := exists_cosine_dual (Real.log (n : ℝ)) hnlog s hnot hpos
  refine ⟨f, ?_⟩
  intro m hm hmX
  by_cases he : m = n
  · subst m
    simpa using hf
  · rw [if_neg he]
    exact hz _ (Finset.mem_image.mpr
      ⟨m, Finset.mem_erase.mpr ⟨he, Finset.mem_Icc.mpr ⟨hm, hmX⟩⟩, rfl⟩)

def logWeight (X m : ℕ) : ℝ :=
  Real.exp (Real.log (m : ℝ) * -(1 / 2 + width X))

theorem logWeight_pos (X m : ℕ) : 0 < logWeight X m := Real.exp_pos _

theorem exists_weighted_log_dual (X n : ℕ) (hn : 2 ≤ n) (hnX : n ≤ X) :
    ∃ f : Test, ∀ m : ℕ, 2 ≤ m → m ≤ X →
      logWeight X m * moment f (Real.log (m : ℝ)) = if m = n then 1 else 0 := by
  obtain ⟨f, hf⟩ := exists_log_dual X n hn hnX
  refine ⟨(logWeight X n)⁻¹ • f, ?_⟩
  intro m hm hmX
  rw [moment_smul, hf m hm hmX]
  by_cases he : m = n
  · subst m
    simp [ne_of_gt (logWeight_pos X n)]
  · simp [he]

/-- Selection depends only on the finite integer frequency set, not primes. -/
theorem exists_logarithmic_test_family :
    ∃ f : ℕ → ℕ → Test, ∀ X n : ℕ, 2 ≤ n → n ≤ X →
      ∀ m : ℕ, 2 ≤ m → m ≤ X →
        logWeight X m * moment (f X n) (Real.log (m : ℝ)) =
          if m = n then 1 else 0 := by
  classical
  have h : ∀ X n : ℕ, ∃ f : Test, 2 ≤ n → n ≤ X →
      ∀ m : ℕ, 2 ≤ m → m ≤ X →
        logWeight X m * moment f (Real.log (m : ℝ)) =
          if m = n then 1 else 0 := by
    intro X n
    by_cases hv : 2 ≤ n ∧ n ≤ X
    · obtain ⟨f, hf⟩ := exists_weighted_log_dual X n hv.1 hv.2
      exact ⟨f, fun _ _ => hf⟩
    · exact ⟨0, fun hn hnX => False.elim (hv ⟨hn, hnX⟩)⟩
  choose f hf using h
  exact ⟨f, hf⟩

end AttackOnTPC.FiniteDual
