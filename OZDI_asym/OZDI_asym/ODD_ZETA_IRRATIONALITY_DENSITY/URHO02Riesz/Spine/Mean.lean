import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHO02Riesz.Spine.Compare

/-!
The project pole row is zero at 1 and one thereafter. Its first Riesz
mean at a positive integer N is exactly (N-1)(N-2)/(2N). Including this
endpoint correction gives the reverse of the former fourth_mean transfer.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.O02Riesz

open Filter SplitPNT Infrastructure SelectedRealization WX06

variable (K : Type) [Field K] [NumberField K]

theorem fieldError_one : fieldError K 1 = 0 := by
  have hp : onePole.row 1 = 0 := by
    simpa [PoleList.mainTerm] using onePole.main_one
  have hs : fieldError K (0 + 1) - fieldError K 0 =
      LSeries.logMul (WX03.Descent.fieldRow K) (0+1) - onePole.row (0+1) := by
    unfold fieldError
    rw [partial_step, Pi.sub_apply]
  have hzero : fieldError K 0 = 0 := by simp [fieldError, partial_zero]
  simpa [hzero, hp, LSeries.logMul] using hs

theorem field_prefix (k : ℕ) :
    (∑ n ∈ Finset.range (k + 1 + 1), fieldLambda K n) =
      (fieldError K (k + 1)).re + (k : ℝ) := by
  induction k with
  | zero =>
    simp [Finset.sum_range_succ, fieldLambda, LSeries.logMul, fieldError_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    have hs := congrArg Complex.re (field_step K (k + 1) (by omega))
    simp only [Complex.sub_re, Complex.one_re] at hs
    unfold fieldLambda
    linarith only [hs]

theorem field_prefix_total (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), ∑ n ∈ Finset.range (j + 1), fieldLambda K n) =
      prefixReal (fieldError K) (k + 1) + (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  induction k with
  | zero =>
    simp [prefixReal, fieldLambda, LSeries.logMul]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, field_prefix K k]
    have hs : prefixReal (fieldError K) (k + 1 + 1) =
        prefixReal (fieldError K) (k + 1) + (fieldError K (k + 1)).re := by
      unfold prefixReal
      rw [Finset.sum_range_succ, if_neg (Nat.succ_ne_zero k)]
    rw [hs, Nat.cast_succ]
    ring

theorem field_riesz_exact (N : ℕ) (hN : 0 < N) :
    riesz (fieldLambda K) N = prefixAverage (fieldError K) N +
      ((N : ℝ) - 1) * ((N : ℝ) - 2) / (2 * (N : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  unfold riesz prefixAverage
  rw [← prefix_eq_riesz, field_prefix_total, Nat.cast_succ]
  have hp : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem fieldFourth_of_mean {a : ℝ} (ha : 0 < a) (h : MeanLower (fieldError K) a) :
    FieldFourth K a := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨C + 2, by positivity, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hc
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop (0 : ℕ)] with m hm hm0
  have hm4 : 0 < m^4 := by positivity
  have hle : m ≤ m^4 := by
    rw [show (4:ℕ) = 3 + 1 by rfl, pow_succ]
    exact le_mul_of_one_le_left (Nat.zero_le _) (show 0 < m^3 by positivity)
  have hl := hN₀ (m^4) (hm.trans hle)
  have hn : (0 : ℝ) < ((m^4 : ℕ) : ℝ) := Nat.cast_pos.mpr hm4
  have hone : (1 : ℝ) ≤ ((m^4 : ℕ) : ℝ) :=
    by exact_mod_cast (show 1 ≤ m^4 from hm4)
  have hp := Real.one_le_rpow hone ha.le
  have hcorr : ∀ x : ℝ, 0 < x → x / 2 - 2 ≤ (x - 1) * (x - 2) / (2 * x) := by
    intro x hx
    rw [le_div_iff₀ (by positivity : 0 < 2 * x)]
    linarith
  rw [field_riesz_exact K _ hm4, add_mul]
  linarith only [hl, hp, hcorr _ hn]

variable [IsGalois ℚ K]

theorem fourth_of_mean {a : ℝ} (ha : 1/2 < a) (h : MeanLower (fieldError K) a) :
    FourthAt K a :=
  fourth_of_fieldFourth K ha (fieldFourth_of_mean K (by linarith) h)

theorem fourth_iff_mean {a : ℝ} (ha : 1/2 < a) :
    FourthAt K a ↔ MeanLower (fieldError K) a :=
  ⟨fourth_mean K ha, fourth_of_mean K ha⟩

theorem fieldFourth_iff_mean {a : ℝ} (ha : 1/2 < a) :
    FieldFourth K a ↔ MeanLower (fieldError K) a :=
  (fourth_iff_fieldFourth K ha).symm.trans (fourth_iff_mean K ha)

theorem lower_iff_fourth :
    Lower (fieldError K) ↔ ∀ a : ℝ, 1/2 < a → FourthAt K a := by
  constructor
  · intro h a ha
    apply fourth_of_mean K ha
    have hm : MeanLower (fieldError K) (1/2 + (a - 1/2)) := h _ (sub_pos.mpr ha)
    rwa [show (1:ℝ)/2 + (a - 1/2) = a by ring] at hm
  · intro h ε hε
    exact fourth_mean K (lt_add_of_pos_right _ hε) (h _ (lt_add_of_pos_right _ hε))

end Secondgen.Admission.OddURH.O02Riesz

end
