import NOWHERE_DENSE_SPECTRAL_SET.FiberSwitching

/-! B01 exact loss budget and local omitted-cell receiver.
The finite switching identity supplies spectrality; this file supplies
the arithmetic common core and one-step cost without claiming an
infinite persistent-hole sequence. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory Set
open scoped ENNReal BigOperators

def switchCommon {d k : ℕ} (A₀ : Finset (GridIndex d))
    (A : SwitchDigit d k → Finset (GridIndex d)) : Finset (GridIndex d) :=
  switchCarrier (fun b => A₀ ∩ A b)

def switchBad {d k : ℕ} (A₀ : Finset (GridIndex d))
    (A : SwitchDigit d k → Finset (GridIndex d)) : Finset (SwitchDigit d k) :=
  Finset.univ.filter (fun b => A b ≠ A₀)

def switchLoss {d k q : ℕ} (A₀ : Finset (GridIndex d))
    (A : SwitchDigit d k → Finset (GridIndex d)) : ℝ≥0∞ :=
  ((switchBad A₀ A).card * A₀.card : ℕ) *
    (ENNReal.ofReal (((k*q : ℕ) : ℝ)⁻¹))^d

theorem NDS_switchRefines {d k q : ℕ} (b : SwitchDigit d k)
    (a : GridIndex d) :
    gridRefines q (k*q) a (switchCarrierCode ⟨b,a⟩) := by
  intro i
  constructor
  · change a i*(k*q) ≤ (k*a i+(b i).val)*q
    calc
      _ = (k*a i)*q := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · change (k*a i+(b i).val+1)*q ≤ (a i+1)*(k*q)
    have h : (b i).val+1 ≤ k := Nat.succ_le_of_lt (b i).isLt
    calc
      _ = (k*a i+((b i).val+1))*q := by ring
      _ ≤ (k*a i+k)*q := Nat.mul_le_mul_right _ (Nat.add_le_add_left h _)
      _ = _ := by ring

theorem NDS_switchCommon_left {d k q : ℕ} (A₀ : Finset (GridIndex d))
    (A : SwitchDigit d k → Finset (GridIndex d)) :
    ∀ c ∈ switchCommon A₀ A, ∃ a ∈ A₀, gridRefines q (k*q) a c := by
  intro c hc
  change c ∈ (Finset.univ.sigma (fun b => A₀ ∩ A b)).image switchCarrierCode at hc
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
  exact ⟨p.2,(Finset.mem_inter.mp (Finset.mem_sigma.mp hp).2).1,
    NDS_switchRefines p.1 p.2⟩

theorem NDS_switchCommon_subset {d k : ℕ} (A₀ : Finset (GridIndex d))
    (A : SwitchDigit d k → Finset (GridIndex d)) :
    switchCommon A₀ A ⊆ switchCarrier A := by
  intro c hc
  change c ∈ (Finset.univ.sigma (fun b => A₀ ∩ A b)).image switchCarrierCode at hc
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
  exact Finset.mem_image.mpr ⟨p,Finset.mem_sigma.mpr
    ⟨Finset.mem_univ _,(Finset.mem_inter.mp (Finset.mem_sigma.mp hp).2).2⟩,rfl⟩

theorem NDS_switchCommon_right {d k q : ℕ} (A₀ : Finset (GridIndex d))
    (A : SwitchDigit d k → Finset (GridIndex d)) :
    ∀ c ∈ switchCommon A₀ A, ∃ a ∈ switchCarrier A,
      gridRefines (k*q) (k*q) a c := by
  intro c hc
  refine ⟨c,NDS_switchCommon_subset A₀ A hc,?_⟩
  intro i
  exact ⟨le_rfl,le_rfl⟩

theorem NDS_switchCard_sum {d k : ℕ} (hk : 0 < k)
    (A : SwitchDigit d k → Finset (GridIndex d)) :
    (switchCarrier A).card = ∑ b, (A b).card := by
  rw [switchCarrier,Finset.card_image_of_injOn (NDS_switchCarrier_inj hk).injOn,
    Finset.card_sigma]

/-- At most one full fiber of mass is lost for each changed digit. -/
theorem NDS_switch_common_card_budget {d k : ℕ} (hk : 0 < k)
    (A₀ : Finset (GridIndex d)) (A : SwitchDigit d k → Finset (GridIndex d)) :
    k^d * A₀.card ≤ (switchCommon A₀ A).card +
      (switchBad A₀ A).card * A₀.card := by
  have h (b : SwitchDigit d k) :
      A₀.card ≤ (A₀ ∩ A b).card + (if A b ≠ A₀ then A₀.card else 0) := by
    by_cases he : A b = A₀
    · simp [he]
    · simp [he]
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (SwitchDigit d k)))
    (fun b _ => h b)
  rw [Finset.sum_add_distrib] at hsum
  have hbad : (∑ b : SwitchDigit d k, if A b ≠ A₀ then A₀.card else 0) =
      (switchBad A₀ A).card * A₀.card := by
    rw [← Finset.sum_filter]
    simp [switchBad]
  rw [hbad] at hsum
  rw [switchCommon,NDS_switchCard_sum hk]
  simpa [Fintype.card_pi] using hsum

/-- Write cardinal grid mass as one real rational expression. -/
theorem NDS_gridMass_ofReal {d : ℕ} (q : ℕ) (A : Finset (GridIndex d)) :
    gridMass q A = ENNReal.ofReal ((A.card : ℝ)*((q : ℝ)⁻¹)^d) := by
  rw [gridMass,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by positivity : 0 ≤ (q : ℝ)⁻¹)]

/-- Cardinal balance becomes exact Lebesgue mass after full digit refinement. -/
theorem NDS_switch_mass_eq {d k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (A₀ : Finset (GridIndex d)) (A : SwitchDigit d k → Finset (GridIndex d))
    (hcard : ∀ b, (A b).card = A₀.card) :
    gridMass (k*q) (switchCarrier A) = gridMass q A₀ := by
  rw [NDS_gridMass_ofReal,NDS_gridMass_ofReal,
    NDS_switchCarrier_card hk A A₀ hcard]
  congr 1
  have hkr : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hqr : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  push_cast
  rw [mul_inv_rev, mul_pow]
  calc
    (k : ℝ)^d * (A₀.card : ℝ) * ((q : ℝ)⁻¹^d * (k : ℝ)⁻¹^d) =
        (A₀.card : ℝ) * (q : ℝ)⁻¹^d * ((k : ℝ)^d * (k : ℝ)⁻¹^d) := by ring
    _ = _ := by rw [← mul_pow,mul_inv_cancel₀ hkr,one_pow,mul_one]

/-- Both B01 cost inequalities follow from the same exact finite budget. -/
theorem NDS_switch_cost {d k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (A₀ : Finset (GridIndex d)) (A : SwitchDigit d k → Finset (GridIndex d))
    (hcard : ∀ b, (A b).card = A₀.card) :
    gridMass q A₀ ≤ gridMass (k*q) (switchCommon A₀ A) + switchLoss (q := q) A₀ A ∧
    gridMass (k*q) (switchCarrier A) ≤
      gridMass (k*q) (switchCommon A₀ A) + switchLoss (q := q) A₀ A := by
  have hmass := NDS_switch_mass_eq hk hq A₀ A hcard
  have hc := NDS_switch_common_card_budget hk A₀ A
  have hcast : ((k^d * A₀.card : ℕ) : ℝ≥0∞) ≤
      ((switchCommon A₀ A).card : ℝ≥0∞) +
      ((switchBad A₀ A).card * A₀.card : ℕ) := by exact_mod_cast hc
  have hright : gridMass (k*q) (switchCarrier A) ≤
      gridMass (k*q) (switchCommon A₀ A) + switchLoss (q := q) A₀ A := by
    unfold gridMass switchLoss
    rw [NDS_switchCarrier_card hk A A₀ hcard,← add_mul]
    exact mul_le_mul_right' hcast _
  exact ⟨hmass ▸ hright,hright⟩

/-- Exact omission of a switched-out digit, by injectivity of the encoding. -/
theorem NDS_switch_omitted {d k : ℕ} (hk : 0 < k)
    (A : SwitchDigit d k → Finset (GridIndex d))
    (b : SwitchDigit d k) (a : GridIndex d) (ha : a ∉ A b) :
    switchCarrierCode ⟨b,a⟩ ∉ switchCarrier A := by
  intro hc
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp hc
  have hep := NDS_switchCarrier_inj hk he
  subst p
  exact ha (Finset.mem_sigma.mp hp).2

/-- Same-modulus distinct cells have disjoint interiors. -/
theorem NDS_gridApart_of_ne {d : ℕ} (r : ℕ) {a b : GridIndex d} (h : a ≠ b) :
    gridApart r r a b := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨i,?_⟩
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · exact Or.inl (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hlt))
  · exact Or.inr (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hgt))

theorem NDS_switch_local_hole {d k q : ℕ} (hk : 0 < k)
    (A : SwitchDigit d k → Finset (GridIndex d))
    (b : SwitchDigit d k) (a : GridIndex d) (ha : a ∉ A b) :
    gridRefines q (k*q) a (switchCarrierCode ⟨b,a⟩) ∧
      ∀ c ∈ switchCarrier A, gridApart (k*q) (k*q) c (switchCarrierCode ⟨b,a⟩) := by
  refine ⟨NDS_switchRefines b a,?_⟩
  intro c hc
  apply NDS_gridApart_of_ne
  intro he
  exact NDS_switch_omitted hk A b a ha (he ▸ hc)

#print axioms NDS_switchCommon_left
#print axioms NDS_switchCommon_right
#print axioms NDS_switch_common_card_budget
#print axioms NDS_switch_mass_eq
#print axioms NDS_switch_cost
#print axioms NDS_switch_local_hole

end NowhereDenseSpectralNative
