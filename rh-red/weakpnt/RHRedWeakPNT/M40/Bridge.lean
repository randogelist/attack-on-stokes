import RHRedWeakPNT.M40.Resolvent
import RHRedWeakPNT.M40.Direct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
Even real samples of the primitive responses. The mass at two, odd moment
uniqueness and the shift calculation are separated from the analytic inputs.
The finite comparisons are explicit.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace GPArithmetic.M40.BridgeDraft
open GPArithmetic.M149 GPArithmetic.M40.RR

def d (q : ℕ) : ℝ := q.totient
def oddCount (q : ℕ) : ℝ := if q = 2 then 0 else d q / 2
def evenCount (q : ℕ) : ℝ := d q - oddCount q
def J (q : ℕ) : ℝ := 3 + conductorTotal q - d q * gammaMean q

-- The only arguments of the real response needed are s = 2, 4, 6, ...
def shift (r : ℕ) : ℕ := 2*r + 2
def arch (q r : ℕ) : ℝ :=
  let s : ℝ := shift r
  J q / 2 + 1/s + 1/(s-1) - 3/2 +
    ∑ i ∈ Finset.range r, (evenCount q / (2*(i : ℝ)+2) + oddCount q / (2*(i : ℝ)+3))

def primeSeries (q : ℕ) [NeZero q] (s : ℕ) : ℝ :=
  ∑' m : ℕ, ∑ χ : DirichletCharacter ℂ q,
    (primitiveValue m χ).re * ArithmeticFunction.vonMangoldt m / (m : ℝ)^s

def pole {q : ℕ} [NeZero q] (s : ℕ) (z : StripZero q) : ℝ :=
  (GPArithmetic.M149.multiplicity z : ℝ) * (((s : ℂ) - zeroLocation z)⁻¹).re

def LevelSamples : Prop :=
  ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ r : ℕ,
    HasSum (pole (q := q) (shift r)) (arch q r - primeSeries q (shift r))

-- This is the finite character sum in primitiveSlope_nonpos.
theorem prime_at_two (q : ℕ) [NeZero q] : primeSeries q 2 = -primitiveSlope q := by
  let f := fun (χ : DirichletCharacter ℂ q) (m : ℕ) =>
    (primitiveValue m χ).re * ArithmeticFunction.vonMangoldt m / (m : ℝ)^2
  have h : HasSum (fun m : ℕ => ∑ χ : DirichletCharacter ℂ q, f χ m) (-primitiveSlope q) := by
    unfold primitiveSlope
    rw [← Finset.sum_neg_distrib]
    refine hasSum_sum (f := f) fun χ _ => ?_
    letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    exact slope_expansion χ.primitiveCharacter
  exact h.tsum_eq

-- No new product theorem is needed once LevelSamples has been obtained.
theorem hadamard_of_samples (hl : LevelSamples) : HadamardIdentity := by
  intro q inst hq
  have ha : arch q 0 = J q / 2 := by norm_num [arch, shift] <;> ring
  have h := (hl q hq 0).mul_left (2 : ℝ)
  rw [ha, show shift 0 = 2 by rfl, prime_at_two] at h
  have ht : 2 * (J q / 2 - -primitiveSlope q) =
      3 + conductorTotal q - q.totient * gammaMean q + 2 * primitiveSlope q := by
    unfold J d
    ring
  rw [ht] at h
  refine h.congr_fun (fun z => ?_)
  norm_num [pole, hadamardWeight] <;> ring

def W (q : ℕ) [NeZero q] : ℝ := J q + 2 * primitiveSlope q
def u (q : ℕ) [NeZero q] : ℝ := ∑' z : StripZero q, pole 1 z
def k (q : ℕ) : ℝ := 1 - evenCount q
def b (q : ℕ) [NeZero q] : ℝ := u q + J q / 2 - 5/2 - oddCount q
def Bstar (q : ℕ) [NeZero q] : ℝ := (J q + W q) / 2 - 3 + evenCount q

def tail (q : ℕ) (y : ℝ) : ℝ :=
  ∑' a : ℕ,
    (if Even (a + 2) then evenCount q else oddCount q) *
      (1 - (y⁻¹)^(a+1)) / (((a : ℝ) + 2) * ((a : ℝ) + 1))

def remTerm (q : ℕ) [NeZero q] (y : ℝ) : ℝ :=
  oddCount q * (Real.log y + 1) - Bstar q + tail q y

def Aprof (q : ℕ) (x : ℝ) : ℝ := x^3 * primitiveTotal q x⁻¹
def Zprof (q : ℕ) [NeZero q] (x : ℝ) : ℝ :=
  x^3 * (∑' z : StripZero q, zeroTerm x⁻¹ z)
def Eprof (q : ℕ) [NeZero q] (x : ℝ) : ℝ :=
  let y := x⁻¹
  x^3 * (y^2 / 2 + y * (k q * (Real.log y - 1) + b q) + remTerm q y)

def OddDetermines : Prop :=
  ∀ f g : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) → ContinuousOn g (Set.Icc 0 1) →
    (∀ n : ℕ, moment f (2*n+1) = moment g (2*n+1)) →
    ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = g x

theorem sqrt_moment (f : ℝ → ℝ) (n : ℕ) :
    moment (f ∘ Real.sqrt) n = 2 * moment f (2*n+1) := by
  have he := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := 1) (f := fun t : ℝ => t^2) (f' := fun t => 2*t)
    (g := fun y : ℝ => y^n * f (Real.sqrt y))
    (by fun_prop) (fun t _ => by simpa using (hasDerivAt_pow 2 t))
    (fun t ht => by
      have ht0 : 0 < t := by simpa using ht.1
      positivity)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0), one_pow, Function.comp_apply] at he
  simp only [moment, Function.comp_apply]
  rw [← he, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [Set.uIcc_of_le zero_le_one] at ht
  change (t^2)^n * f (Real.sqrt (t^2)) * (2*t) = 2 * (t^(2*n+1) * f t)
  rw [Real.sqrt_sq ht.1, pow_add t (2*n) 1, pow_mul t 2 n]
  ring

theorem odd_determines : OddDetermines := by
  intro f g hf hg hm x hx
  have hs : Set.MapsTo Real.sqrt (Set.Icc (0:ℝ) 1) (Set.Icc 0 1) :=
    fun t ht => ⟨Real.sqrt_nonneg t, Real.sqrt_le_one.mpr ht.2⟩
  have hm' : ∀ n : ℕ, moment (f ∘ Real.sqrt) n = moment (g ∘ Real.sqrt) n := by
    intro n
    rw [sqrt_moment, sqrt_moment, hm n]
  have hx2 : x^2 ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sq_nonneg _, pow_le_one₀ hx.1 hx.2⟩
  have he := moment_unique (hf.comp Real.continuous_sqrt.continuousOn hs)
    (hg.comp Real.continuous_sqrt.continuousOn hs) hm' hx2
  simpa only [Function.comp_apply, Real.sqrt_sq hx.1] using he

def CompactMatch : Prop :=
  ∀ (q : ℕ) [NeZero q], 2 ≤ q →
    ContinuousOn (Eprof q - Aprof q) (Set.Icc 0 1) ∧
    ContinuousOn (Zprof q) (Set.Icc 0 1) ∧
    ∀ n : ℕ, moment (Eprof q - Aprof q) (2*n+1) = moment (Zprof q) (2*n+1)

def Bounds : Prop :=
  ∀ (q : ℕ) [NeZero q], 2 ≤ q →
    |k q| ≤ d q ∧ |b q| ≤ d q * (6 + 3 * Real.log q) ∧
    ∀ y : ℝ, 8 ≤ y → |remTerm q y| ≤ d q * (Real.sqrt y * (26 + Real.log q))

theorem shift_of_match (ho : OddDetermines) (hc : CompactMatch) (hb : Bounds) :
    PerronEstimates := by
  constructor
  intro q inst hq
  obtain ⟨hk, hbb, hr⟩ := hb q hq
  refine ⟨k q, b q, hk, hbb, ?_⟩
  intro y hy
  have hy0 : 0 < y := by linarith
  have hx : y⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨inv_nonneg.mpr hy0.le, inv_le_one_of_one_le₀ (by linarith)⟩
  obtain ⟨he, hz, hm⟩ := hc q hq
  have heq := ho _ _ he hz hm _ hx
  simp only [Pi.sub_apply, Eprof, Aprof, Zprof, inv_inv] at heq
  rw [← mul_sub] at heq
  have h := mul_left_cancel₀ (show (y⁻¹)^3 ≠ 0 by positivity) heq
  have hid : primitiveTotal q y - y^2/2 + (∑' z : StripZero q, zeroTerm y z) -
      y * (k q * (Real.log y - 1) + b q) = remTerm q y := by linarith only [h]
  rw [hid]
  exact hr y hy

theorem close
    (samples : DirichletLZerosOnLine → LevelSamples)
    (profiles : DirichletLZerosOnLine → LevelSamples → CompactMatch)
    (estimates : DirichletLZerosOnLine → LevelSamples → Bounds)
    (hf : FiniteComparisons) (hg : DirichletLZerosOnLine) : AllYes := by
  have hl := samples hg
  have hp := shift_of_match odd_determines (profiles hg hl) (estimates hg hl)
  exact allYes_of_grh_with_finite (hadamard_of_samples hl) (fun _ => hp) hf hg

#print axioms odd_determines
#print axioms hadamard_of_samples
#print axioms close
end GPArithmetic.M40.BridgeDraft
end
