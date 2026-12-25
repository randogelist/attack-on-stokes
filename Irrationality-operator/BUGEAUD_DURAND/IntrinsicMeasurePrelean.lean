import BUGEAUD_DURAND.UniformGridPrelean
import BUGEAUD_DURAND.LowerSupportPrelean
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProductMeasure

/-! Masked ternary fair-digit measure, providing the actual intrinsic
Cantor lower bound whenever a deterministic mask has enough free digits.
All measure and grid inputs are derived, not assumed. Source-only PreLean. -/
namespace BugeaudDurand.IntrinsicMeasure

open Set Filter MeasureTheory
open scoped ENNReal BigOperators NNReal
open BugeaudDurand.Prefix BugeaudDurand.Cover BugeaudDurand.Grid
open BugeaudDurand.GoodTail BugeaudDurand.Frostman BugeaudDurand.UniformGrid
open BugeaudDurand.WeightedFlow BugeaudDurand.LowerSupport
open OMA.S_bugeaud_durand_cantor_irrationality_exponents

noncomputable section

abbrev Bits := ℕ → Fin 2

def fair : Measure (Fin 2) := (PMF.uniformOfFintype (Fin 2)).toMeasure

instance fair_isProbability : IsProbabilityMeasure fair := by
  unfold fair
  infer_instance

theorem BD_fair_singleton (b : Fin 2) : fair {b} = (2 : ENNReal)⁻¹ := by
  unfold fair
  rw [PMF.toMeasure_apply_singleton _ b (measurableSet_singleton b)]
  simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,Nat.cast_ofNat]

def bitLaw : Measure Bits := Measure.infinitePi (fun _ : ℕ => fair)

instance bitLaw_isProbability : IsProbabilityMeasure bitLaw := by
  unfold bitLaw
  infer_instance

/-- At every free position use the sampled fair bit; all other positions
are exactly zero, not merely small in expectation. -/
def maskedDigits (free : ℕ → Bool) (z : Bits) (i : ℕ) : Fin 3 :=
  if free i && decide (z i = 1) then 2 else 0

def maskedValue (free : ℕ → Bool) (z : Bits) : ℝ :=
  Real.ofDigits (maskedDigits free z)

theorem BD_masked_allowed (free : ℕ → Bool) (z : Bits) (i : ℕ) :
    maskedDigits free z i ≠ 1 := by
  unfold maskedDigits
  split <;> decide

theorem BD_masked_mem_cantor (free : ℕ → Bool) (z : Bits) :
    maskedValue free z ∈ cantorSet := by
  rw [cantorSet_eq_zero_two_ofDigits]
  exact ⟨maskedDigits free z, BD_masked_allowed free z,rfl⟩

theorem BD_measurable_maskedDigits (free : ℕ → Bool) :
    Measurable (maskedDigits free) := by
  apply measurable_pi_lambda
  intro i
  exact (measurable_of_countable
    (fun b : Fin 2 => if free i && decide (b = 1) then (2 : Fin 3) else 0)).comp
      (measurable_pi_apply i)

theorem BD_measurable_maskedValue (free : ℕ → Bool) :
    Measurable (maskedValue free) :=
  Real.continuous_ofDigits.measurable.comp (BD_measurable_maskedDigits free)

def maskedLaw (free : ℕ → Bool) : Measure ℝ :=
  bitLaw.map (maskedValue free)

instance maskedLaw_isProbability (free : ℕ → Bool) :
    IsProbabilityMeasure (maskedLaw free) := by
  constructor
  rw [maskedLaw, Measure.map_apply (BD_measurable_maskedValue free) MeasurableSet.univ]
  simp

theorem BD_maskedLaw_cantor (free : ℕ → Bool) : maskedLaw free cantorSet = 1 := by
  have he : maskedValue free ⁻¹' cantorSet = Set.univ := by
    ext z
    simp only [Set.mem_preimage,Set.mem_univ,iff_true]
    exact BD_masked_mem_cantor free z
  rw [maskedLaw, Measure.map_apply (BD_measurable_maskedValue free)
    isClosed_cantorSet.measurableSet, he, measure_univ]

def freePositions (free : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun i => free i)

def freeCount (free : ℕ → Bool) (n : ℕ) : ℕ := (freePositions free n).card

def maskedPrefix (free : ℕ → Bool) (z : Bits) (n : ℕ) : Word n :=
  wordOfDigits (maskedDigits free z) n

def maskedCylinder (free : ℕ → Bool) (n : ℕ) (w : Word n) : Set Bits :=
  {z | maskedPrefix free z n = w}

def bitOf (b : Bool) : Fin 2 := if b then 1 else 0

theorem BD_masked_free_agrees (free : ℕ → Bool) (z : Bits) {n : ℕ}
    (i : Fin n) (hi : free i.val = true) :
    z i.val = bitOf (maskedPrefix free z n i) := by
  unfold maskedPrefix wordOfDigits maskedDigits bitOf
  rw [hi]
  generalize z i.val = b
  fin_cases b <;> decide

def requiredBit {n : ℕ} (w : Word n) (i : ℕ) : Set (Fin 2) :=
  if hi : i < n then {bitOf (w ⟨i,hi⟩)} else Set.univ

/-- A prefix event is contained in the finite rectangle specifying the
free bits. Incompatible forced digits have mass zero automatically. -/
theorem BD_masked_cylinder_subset (free : ℕ → Bool) (n : ℕ) (w : Word n) :
    maskedCylinder free n w ⊆ Set.pi (freePositions free n : Set ℕ) (requiredBit w) := by
  intro z hz i hi
  have h := Finset.mem_filter.mp (show i ∈ freePositions free n from hi)
  have hn := Finset.mem_range.mp h.1
  change z i ∈ requiredBit w i
  rw [requiredBit,dif_pos hn,Set.mem_singleton_iff]
  have hp := BD_masked_free_agrees free z (⟨i,hn⟩ : Fin n) h.2
  change maskedPrefix free z n = w at hz
  simpa only [hz] using hp

theorem BD_masked_cylinder_mass_le (free : ℕ → Bool) (n : ℕ) (w : Word n) :
    bitLaw (maskedCylinder free n w) ≤ ((2 : ENNReal)⁻¹) ^ freeCount free n := by
  classical
  calc
    _ ≤ bitLaw (Set.pi (freePositions free n : Set ℕ) (requiredBit w)) :=
      measure_mono (BD_masked_cylinder_subset free n w)
    _ = ∏ i ∈ freePositions free n, fair (requiredBit w i) := by
      rw [bitLaw, Measure.infinitePi_pi (fun _ : ℕ => fair)
        (s := freePositions free n) (t := requiredBit w)]
      intro i hi
      rw [requiredBit,dif_pos (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)]
      exact measurableSet_singleton _
    _ = _ := by
      unfold freeCount
      rw [← Finset.prod_const]
      apply Finset.prod_congr rfl
      intro i hi
      rw [requiredBit,dif_pos (Finset.mem_range.mp (Finset.mem_filter.mp hi).1),
        BD_fair_singleton]

theorem BD_masked_value_mem_cylinder (free : ℕ → Bool) (z : Bits) (n : ℕ) :
    maskedValue free z ∈ cylinderInterval (maskedPrefix free z n) := by
  unfold maskedValue maskedPrefix
  rw [Real.ofDigits_eq_sum_add_ofDigits (maskedDigits free z) n,
    BD_digit_prefix_sum (maskedDigits free z) (BD_masked_allowed free z) n]
  have h0 := Real.ofDigits_nonneg (fun i : ℕ => maskedDigits free z (i+n))
  have h1 := Real.ofDigits_le_one (fun i : ℕ => maskedDigits free z (i+n))
  have hr := BD_cylinderRadius_pos n
  change cylinderAnchor _ ≤ cylinderAnchor _ +
    cylinderRadius n * Real.ofDigits (fun i => maskedDigits free z (i+n)) ∧ _
  constructor
  · linarith [mul_nonneg hr.le h0]
  · change cylinderAnchor _ + cylinderRadius n *
        Real.ofDigits (fun i => maskedDigits free z (i+n)) ≤
      cylinderAnchor _ + cylinderRadius n
    linarith [mul_le_mul_of_nonneg_left h1 hr.le]

/-- The only numerical requirement is the free-prefix count.
This is checked on the actual mask, rather than a measure assumption. -/
theorem BD_free_count_power (free : ℕ → Bool) (n : ℕ) (s : ℝ)
    (hcount : s*(n:ℝ)*Real.log 3 ≤ (freeCount free n : ℝ)*Real.log 2) :
    ((2:ℝ)^(freeCount free n))⁻¹ ≤ threshold s n := by
  unfold threshold weight
  rw [Nat.sub_zero]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3)]
  apply Real.exp_le_exp.mpr
  nlinarith only [hcount]

theorem BD_masked_grid (free : ℕ → Bool) (s : ℝ) (N : ℕ)
    (hcount : ∀ n : ℕ, N ≤ n →
      s*(n:ℝ)*Real.log 3 ≤ (freeCount free n : ℝ)*Real.log 2) :
    UniformGrid (maskedLaw free) s N := by
  classical
  intro n hn x y hxy
  let W := meetingWords n x y
  have hcover : maskedValue free ⁻¹' Set.Icc x y ⊆
      ⋃ a ∈ W, maskedCylinder free n a := by
    intro z hz
    let a := maskedPrefix free z n
    have ha : a ∈ W := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,⟨maskedValue free z,BD_masked_value_mem_cylinder free z n,hz⟩⟩
    exact Set.mem_iUnion.mpr ⟨a,Set.mem_iUnion.mpr ⟨ha,rfl⟩⟩
  have hm (w : Word n) : bitLaw (maskedCylinder free n w) ≤
      ENNReal.ofReal (threshold s n) := by
    have hp := BD_masked_cylinder_mass_le free n w
    have he : ((2 : ENNReal)⁻¹) ^ freeCount free n =
        ENNReal.ofReal (((2:ℝ)^(freeCount free n))⁻¹) := by
      rw [← inv_pow, ENNReal.ofReal_inv_of_pos (by positivity : 0 < (2:ℝ)^(freeCount free n)),
        ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]
      norm_num
    rw [he] at hp
    exact hp.trans (ENNReal.ofReal_le_ofReal (BD_free_count_power free n s (hcount n hn)))
  rw [maskedLaw, Measure.map_apply (BD_measurable_maskedValue free) measurableSet_Icc]
  calc
    _ ≤ bitLaw (⋃ a ∈ W, maskedCylinder free n a) := measure_mono hcover
    _ ≤ ∑ a ∈ W, bitLaw (maskedCylinder free n a) := measure_biUnion_finset_le W _
    _ ≤ ∑ a ∈ W, ENNReal.ofReal (threshold s n) := Finset.sum_le_sum (fun a _ => hm a)
    _ = ENNReal.ofReal ((W.card : ℝ)*threshold s n) := by
      simp [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast W.card,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg W.card)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (BD_meetingWords_card n x y hxy)
        (inv_nonneg.mpr (BugeaudDurand.Contraction.BD_weight_pos 0 n s).le))

theorem BD_masked_rational_null (free : ℕ → Bool) (s : ℝ) (hs : 0 < s) (N : ℕ)
    (hg : UniformGrid (maskedLaw free) s N) : maskedLaw free rationalRange = 0 := by
  have he : rationalRange = ⋃ q : ℚ, ({(q : ℝ)} : Set ℝ) := by
    ext x
    simp [rationalRange, eq_comm]
  rw [he]
  apply le_antisymm _ zero_le
  calc
    _ ≤ ∑' q : ℚ, maskedLaw free {(q : ℝ)} := measure_iUnion_le _
    _ = 0 := by simp [BD_uniform_grid_singleton_zero (maskedLaw free) s hs N hg]


/-- Specializing every position to free gives the full Cantor law. -/
theorem BD_all_free_count (n : ℕ) : freeCount (fun _ => true) n = n := by
  simp [freeCount,freePositions]

theorem BD_delta_pos_lt_one : 0 < δ ∧ δ < 1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  unfold δ
  exact ⟨div_pos h2 h3,(div_lt_iff₀ h3).mpr (by simpa using h23)⟩

/-- Rational removal preserves positive Cantor mass. -/
theorem BD_irrational_cantor_mass_positive (free : ℕ → Bool) (s : ℝ)
    (hs : 0 < s) (N : ℕ) (hg : UniformGrid (maskedLaw free) s N) :
    0 < maskedLaw free (cantorSet ∩ rationalRangeᶜ) := by
  have hz := BD_masked_rational_null free s hs N hg
  have hsub : cantorSet ⊆ (cantorSet ∩ rationalRangeᶜ) ∪ rationalRange := by
    intro x hx
    by_cases hr : x ∈ rationalRange
    · exact Or.inr hr
    · exact Or.inl ⟨hx,hr⟩
  have hle : (1 : ENNReal) ≤ maskedLaw free (cantorSet ∩ rationalRangeᶜ) := by
    calc
      _ = maskedLaw free cantorSet := (BD_maskedLaw_cantor free).symm
      _ ≤ maskedLaw free ((cantorSet ∩ rationalRangeᶜ) ∪ rationalRange) := measure_mono hsub
      _ ≤ maskedLaw free (cantorSet ∩ rationalRangeᶜ) + maskedLaw free rationalRange :=
        measure_union_le _ _
      _ = _ := by rw [hz,add_zero]
  exact zero_lt_one.trans_le hle

/-- The boundary-dimensional lower bound, without a Cantor dimension axiom. -/
theorem BD_cantor_irrational_dim_lower :
    ENNReal.ofReal δ ≤ dimH (cantorSet ∩ rationalRangeᶜ) := by
  have hd := BD_delta_pos_lt_one
  have hlog : Real.log (3:ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hg : UniformGrid (maskedLaw (fun _ => true)) δ 0 := by
    apply BD_masked_grid
    intro n hn
    rw [BD_all_free_count]
    unfold δ
    apply le_of_eq
    field_simp
    <;> ring
  have hp := BD_irrational_cantor_mass_positive (fun _ => true) δ hd.1 0 hg
  have hh := BD_uniform_grid_hausdorff_positive _ δ hd.1 hd.2.le 0 hg _ hp
  let d : ℝ≥0 := ⟨δ,hd.1.le⟩
  have hh' : Measure.hausdorffMeasure (d:ℝ) (cantorSet ∩ rationalRangeᶜ) ≠ 0 :=
    ne_of_gt hh
  have hdim := le_dimH_of_hausdorffMeasure_ne_zero (d := d) hh'
  rw [← ENNReal.ofReal_coe_nnreal] at hdim
  exact hdim

#print axioms BD_cantor_irrational_dim_lower
#print axioms BD_masked_cylinder_mass_le
#print axioms BD_masked_grid
#print axioms BD_masked_rational_null

end
end BugeaudDurand.IntrinsicMeasure
