import NOWHERE_DENSE_SPECTRAL_SET.DelayedHoleGeometry
import Mathlib.Analysis.SpecificLimits.Basic

/-! All-depth spectrality, fixed positive mass and summable arithmetic
loss with a growing radix. The coarse 16-state chain is recycled
modulo 16. This establishes all those arithmetic fields, but expressly
NOT the persistent-hole field: cycling necessarily allows reentry. -/
set_option autoImplicit false
noncomputable section

namespace NowhereDenseSpectralNative

open MeasureTheory
open scoped ENNReal BigOperators

def growRadix (n : ℕ) : ℕ := 2^(n+1)

instance (n : ℕ) : NeZero (growRadix n) := ⟨by unfold growRadix; positivity⟩

def growModulus : ℕ → ℕ
  | 0 => 3
  | n+1 => growRadix n * growModulus n

def growSpectrum : ℕ → Finset (GridIndex 4)
  | 0 => seedL
  | n+1 => switchSpectrum (k := growRadix n) (growModulus n) (growSpectrum n)

def growLift : ℕ → ℕ → Finset (GridIndex 4)
  | 0,s => delayChainState ⟨s % 16,Nat.mod_lt _ (by decide)⟩
  | n+1,s => switchCarrier (k := growRadix n)
      (fun b => growLift n (s + if b = (fun _ => 0) then 1 else 0))

def growFibres (n s : ℕ) (b : SwitchDigit 4 (growRadix n)) :
    Finset (GridIndex 4) :=
  growLift n (s + if b = (fun _ => 0) then 1 else 0)

def growCommon (n s : ℕ) : Finset (GridIndex 4) :=
  switchCommon (growLift n s) (growFibres n s)

def growLoss (n s : ℕ) : ℝ≥0∞ :=
  switchLoss (q := growModulus n) (growLift n s) (growFibres n s)

def growBudget (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (2/27 : ℝ) * (ENNReal.ofReal (1/16 : ℝ))^(n+1)

theorem NDS_growRadix_pos (n : ℕ) : 0 < growRadix n := by
  unfold growRadix
  positivity

theorem NDS_growRadix_ge_two (n : ℕ) : 2 ≤ growRadix n := by
  unfold growRadix
  rw [pow_succ]
  have h : 0 < (2:ℕ)^n := by positivity
  omega

theorem NDS_growModulus_pos (n : ℕ) : 0 < growModulus n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (NDS_growRadix_pos n) ih

theorem NDS_growModulus_ge (n : ℕ) : n+1 ≤ growModulus n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := Nat.mul_le_mul_right (growModulus n) (NDS_growRadix_ge_two n)
    rw [growModulus]
    omega

theorem NDS_growModulus_cofinal : ∀ N m : ℕ,
    ∃ n, N ≤ n ∧ m < growModulus n := by
  intro N m
  refine ⟨max N m,le_max_left _ _,?_⟩
  have h := NDS_growModulus_ge (max N m)
  have hm := le_max_right N m
  omega

/-- All spectral stages, without an upper depth bound. -/
theorem NDS_growLift_spectral (n s : ℕ) :
    gridCyclotomicPair (growModulus n) (growLift n s) (growSpectrum n) := by
  induction n generalizing s with
  | zero => exact NDS_delayChain_state_spectral _
  | succ n ih =>
    change gridCyclotomicPair (growRadix n * growModulus n)
      (switchCarrier (growFibres n s))
      (switchSpectrum (k := growRadix n) (growModulus n) (growSpectrum n))
    apply NDS_gridCyclotomic_fiberSwitch (NDS_growModulus_pos n) (NDS_growRadix_pos n)
    intro b
    exact ih _

theorem NDS_growFibres_card (n s : ℕ) (b : SwitchDigit 4 (growRadix n)) :
    (growFibres n s b).card = (growLift n s).card := by
  unfold growFibres
  exact (NDS_growLift_spectral n _).2.2.2.2.1.trans
    (NDS_growLift_spectral n s).2.2.2.2.1.symm

/-- Exactly constant positive mass, even at unbounded depth. -/
theorem NDS_growLift_mass (n s : ℕ) :
    gridMass (growModulus n) (growLift n s) = ENNReal.ofReal (2/27 : ℝ) := by
  induction n generalizing s with
  | zero =>
    rw [growModulus,growLift,NDS_gridMass_ofReal,NDS_delayChain_card]
    norm_num
  | succ n ih =>
    change gridMass (growRadix n * growModulus n) (switchCarrier (growFibres n s)) = _
    rw [NDS_switch_mass_eq (NDS_growRadix_pos n) (NDS_growModulus_pos n)
      (growLift n s) (growFibres n s) (NDS_growFibres_card n s)]
    exact ih s

theorem NDS_growBad_le_one (n s : ℕ) :
    (switchBad (growLift n s) (growFibres n s)).card ≤ 1 := by
  classical
  have hsub : switchBad (growLift n s) (growFibres n s) ⊆
      {fun _ => (0 : Fin (growRadix n))} := by
    intro b hb
    have hn := (Finset.mem_filter.mp hb).2
    have he : b = (fun _ => 0) := by
      by_contra ht
      apply hn
      simp [growFibres,ht]
    simpa using he
  simpa using Finset.card_le_card hsub

theorem NDS_growInvRadix (n : ℕ) :
    (ENNReal.ofReal ((growRadix n : ℝ)⁻¹))^4 =
      (ENNReal.ofReal (1/16 : ℝ))^(n+1) := by
  rw [← ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_pow (by norm_num)]
  congr 1
  unfold growRadix
  push_cast
  rw [← inv_pow,← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

/-- Only one digit fiber changes, so the exact two-sided grid loss is
bounded by one sixteenth to the power n+1 of the original mass. -/
theorem NDS_growLoss_le (n s : ℕ) : growLoss n s ≤ growBudget n := by
  have hnat : (switchBad (growLift n s) (growFibres n s)).card *
      (growLift n s).card ≤ (growLift n s).card := by
    simpa using Nat.mul_le_mul_right (growLift n s).card (NDS_growBad_le_one n s)
  have hcast : (( (switchBad (growLift n s) (growFibres n s)).card *
      (growLift n s).card : ℕ) : ℝ≥0∞) ≤ (growLift n s).card := by
    exact_mod_cast hnat
  unfold growLoss switchLoss
  calc
    _ ≤ ((growLift n s).card : ℝ≥0∞) *
        (ENNReal.ofReal (((growRadix n * growModulus n : ℕ) : ℝ)⁻¹))^4 :=
      mul_le_mul_right' hcast _
    _ = gridMass (growModulus n) (growLift n s) *
        (ENNReal.ofReal ((growRadix n : ℝ)⁻¹))^4 := by
      push_cast
      rw [mul_inv_rev,ENNReal.ofReal_mul (by positivity),mul_pow]
      unfold gridMass
      ring
    _ = growBudget n := by rw [NDS_growLift_mass,NDS_growInvRadix,growBudget]

/-- Summability follows natively from the geometric majorant. -/
theorem NDS_growBudget_finite : (∑' n, growBudget n) < ⊤ := by
  have hq : ENNReal.ofReal (1/16 : ℝ) < 1 := by
    simpa only [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (by norm_num : 0 < (1:ℝ))).2
        (by norm_num : (1/16:ℝ) < 1)
  unfold growBudget
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_add_one]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (tsub_pos_iff_lt.mpr hq)))

theorem NDS_growLoss_finite (s : ℕ) : (∑' n, growLoss n s) ≠ ⊤ :=
  ((ENNReal.tsum_le_tsum (fun n => NDS_growLoss_le n s)).trans_lt
    NDS_growBudget_finite).ne

/-- Both common-core containments and cost inequalities for every
edge of the infinite spectral tower. The hole requirement is absent. -/
theorem NDS_grow_edge (n s : ℕ) :
    (∀ c ∈ growCommon n s, ∃ a ∈ growLift n s,
      gridRefines (growModulus n) (growModulus (n+1)) a c) ∧
    (∀ c ∈ growCommon n s, ∃ a ∈ growLift (n+1) s,
      gridRefines (growModulus (n+1)) (growModulus (n+1)) a c) ∧
    gridMass (growModulus n) (growLift n s) ≤
      gridMass (growModulus (n+1)) (growCommon n s) + growBudget n ∧
    gridMass (growModulus (n+1)) (growLift (n+1) s) ≤
      gridMass (growModulus (n+1)) (growCommon n s) + growBudget n := by
  have hcost := NDS_switch_cost (NDS_growRadix_pos n) (NDS_growModulus_pos n)
    (growLift n s) (growFibres n s) (NDS_growFibres_card n s)
  refine ⟨?_,?_,?_,?_⟩
  · exact NDS_switchCommon_left (growLift n s) (growFibres n s)
  · exact NDS_switchCommon_right (growLift n s) (growFibres n s)
  · exact hcost.1.trans (add_le_add_left (NDS_growLoss_le n s) _)
  · exact hcost.2.trans (add_le_add_left (NDS_growLoss_le n s) _)

#print axioms NDS_growModulus_cofinal
#print axioms NDS_growLift_spectral
#print axioms NDS_growLift_mass
#print axioms NDS_growLoss_le
#print axioms NDS_growBudget_finite
#print axioms NDS_growLoss_finite
#print axioms NDS_grow_edge

end NowhereDenseSpectralNative
