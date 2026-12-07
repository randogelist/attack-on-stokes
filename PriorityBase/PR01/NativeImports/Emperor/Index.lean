import SingularClosure.TorusSobolev
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The three-prime rational group and its weighted Fourier coefficient space. -/
namespace Emperor

noncomputable section

open Filter
open scoped Topology BigOperators

abbrev Freq := SingularClosure.Frequency
abbrev Velocity := Fin 3 → ℂ
abbrev Coeff := Freq → Velocity
abbrev weight := SingularClosure.torusSobolevWeight

/-- All coordinate moments of the weighted absolute Fourier series converge. -/
def Rapid (a : Coeff) : Prop :=
  ∀ (m : ℕ) (i : Fin 3), Summable (fun k : Freq => weight k ^ m * ‖a k i‖)

/-- Negative exponents record negative Fourier frequencies literally. -/
def encode (k : Freq) : ℚ :=
  (2 : ℚ) ^ (k 0) * (3 : ℚ) ^ (k 1) * (5 : ℚ) ^ (k 2)

theorem encode_pos (k : Freq) : 0 < encode k := by
  unfold encode
  positivity

@[simp] theorem encode_zero : encode 0 = 1 := by simp [encode]

theorem encode_add (k l : Freq) : encode (k + l) = encode k * encode l := by
  simp only [encode, Pi.add_apply, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
    zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), zpow_add₀ (by norm_num : (5 : ℚ) ≠ 0)]
  ac_rfl

def valuations (x : ℚ) : Freq :=
  ![padicValRat 2 x, padicValRat 3 x, padicValRat 5 x]

private theorem valuation_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    padicValRat p (q : ℚ) = if p = q then 1 else 0 := by
  by_cases h : p = q
  · subst q
    simpa using padicValRat.self hp.one_lt
  · have hnd : ¬p ∣ q := fun hd => h ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    simp [h, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]

private theorem valuation_encode_aux (p : ℕ) (hp : p.Prime) (k : Freq) :
    padicValRat p (encode k) =
      k 0 * (if p = 2 then 1 else 0) + k 1 * (if p = 3 then 1 else 0) +
        k 2 * (if p = 5 then 1 else 0) := by
  letI : Fact p.Prime := ⟨hp⟩
  have h2 : padicValRat p (2 : ℚ) = if p = 2 then 1 else 0 :=
    valuation_prime hp (by decide : Nat.Prime 2)
  have h3 : padicValRat p (3 : ℚ) = if p = 3 then 1 else 0 :=
    valuation_prime hp (by decide : Nat.Prime 3)
  have h5 : padicValRat p (5 : ℚ) = if p = 5 then 1 else 0 :=
    valuation_prime hp (by decide : Nat.Prime 5)
  have hn2 : (2 : ℚ) ^ k 0 ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hn3 : (3 : ℚ) ^ k 1 ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hn5 : (5 : ℚ) ^ k 2 ≠ 0 := zpow_ne_zero _ (by norm_num)
  rw [encode, padicValRat.mul (p := p) (mul_ne_zero hn2 hn3) hn5,
    padicValRat.mul (p := p) hn2 hn3]
  simp only [padicValRat.zpow, h2, h3, h5]

@[simp] theorem valuations_encode (k : Freq) : valuations (encode k) = k := by
  funext j
  fin_cases j
  · change padicValRat 2 (encode k) = k 0
    have h := valuation_encode_aux 2 (by decide) k
    norm_num at h
    exact h
  · change padicValRat 3 (encode k) = k 1
    have h := valuation_encode_aux 3 (by decide) k
    norm_num at h
    exact h
  · change padicValRat 5 (encode k) = k 2
    have h := valuation_encode_aux 5 (by decide) k
    norm_num at h
    exact h

theorem encode_injective : Function.Injective encode :=
  (show Function.LeftInverse valuations encode from valuations_encode).injective

def encodeUnit (k : Freq) : ℚˣ := Units.mk0 (encode k) (encode_pos k).ne'

@[simp] theorem encodeUnit_zero : encodeUnit 0 = 1 :=
  Units.ext encode_zero

theorem encodeUnit_add (k l : Freq) : encodeUnit (k + l) = encodeUnit k * encodeUnit l :=
  Units.ext (encode_add k l)

theorem encodeUnit_neg (k : Freq) : encodeUnit (-k) = (encodeUnit k)⁻¹ := by
  calc
    encodeUnit (-k) = (encodeUnit (-k) * encodeUnit k) * (encodeUnit k)⁻¹ := by
      simp [mul_assoc]
    _ = (encodeUnit k)⁻¹ := by rw [← encodeUnit_add]; simp

/-- The subgroup is inside the actual nonzero rationals. -/
def primeSubgroup : Subgroup ℚˣ where
  carrier := Set.range encodeUnit
  one_mem' := ⟨0, encodeUnit_zero⟩
  mul_mem' := by
    rintro _ _ ⟨k, rfl⟩ ⟨l, rfl⟩
    exact ⟨k + l, encodeUnit_add k l⟩
  inv_mem' := by
    rintro _ ⟨k, rfl⟩
    exact ⟨-k, encodeUnit_neg k⟩

abbrev PrimeIndex := ↥primeSubgroup
abbrev ArithmeticCoeff := PrimeIndex → Velocity

def value (g : PrimeIndex) : ℚ := (g.val : ℚ)
def valuation (g : PrimeIndex) : Freq := valuations (value g)

private def asPrime (k : Freq) : PrimeIndex := ⟨encodeUnit k, k, rfl⟩

private theorem valuation_asPrime (k : Freq) : valuation (asPrime k) = k :=
  valuations_encode k

private theorem asPrime_valuation (g : PrimeIndex) : asPrime (valuation g) = g := by
  obtain ⟨k, hk⟩ := g.property
  have h : asPrime k = g := Subtype.ext hk
  rw [← h, valuation_asPrime]

def toPrime : Freq ≃ PrimeIndex where
  toFun := asPrime
  invFun := valuation
  left_inv := valuation_asPrime
  right_inv := asPrime_valuation

@[simp] theorem value_toPrime (k : Freq) : value (toPrime k) = encode k := rfl
@[simp] theorem valuation_toPrime (k : Freq) : valuation (toPrime k) = k :=
  toPrime.left_inv k
@[simp] theorem toPrime_valuation (g : PrimeIndex) : toPrime (valuation g) = g :=
  toPrime.right_inv g
@[simp] theorem toPrime_zero : toPrime 0 = 1 := Subtype.ext encodeUnit_zero
@[simp] theorem toPrime_add (k l : Freq) : toPrime (k+l) = toPrime k * toPrime l :=
  Subtype.ext (encodeUnit_add k l)
@[simp] theorem toPrime_neg (k : Freq) : toPrime (-k) = (toPrime k)⁻¹ :=
  Subtype.ext (encodeUnit_neg k)

@[simp] theorem valuation_one : valuation 1 = 0 := by
  rw [← toPrime_zero, valuation_toPrime]

@[simp] theorem valuation_mul (g h : PrimeIndex) : valuation (g*h) = valuation g + valuation h := by
  obtain ⟨k,rfl⟩ := toPrime.surjective g
  obtain ⟨l,rfl⟩ := toPrime.surjective h
  rw [← toPrime_add, valuation_toPrime, valuation_toPrime, valuation_toPrime]

@[simp] theorem valuation_inv (g : PrimeIndex) : valuation (g⁻¹) = -valuation g := by
  obtain ⟨k,rfl⟩ := toPrime.surjective g
  rw [← toPrime_neg, valuation_toPrime, valuation_toPrime]

def toArithmetic (a : Coeff) (g : PrimeIndex) : Velocity := a (valuation g)
def toFourier (b : ArithmeticCoeff) (k : Freq) : Velocity := b (toPrime k)

@[simp] theorem toFourier_toArithmetic (a : Coeff) : toFourier (toArithmetic a) = a := by
  funext k
  simp [toFourier, toArithmetic]

@[simp] theorem toArithmetic_toFourier (b : ArithmeticCoeff) : toArithmetic (toFourier b) = b := by
  funext g
  simp [toFourier, toArithmetic]

def coefficientEquiv : Coeff ≃ ArithmeticCoeff where
  toFun := toArithmetic
  invFun := toFourier
  left_inv := toFourier_toArithmetic
  right_inv := toArithmetic_toFourier

def ArithmeticRapid (b : ArithmeticCoeff) : Prop :=
  ∀ (m : ℕ) (i : Fin 3), Summable (fun g : PrimeIndex => weight (valuation g) ^ m * ‖b g i‖)

theorem arithmeticRapid_iff (a : Coeff) : ArithmeticRapid (toArithmetic a) ↔ Rapid a := by
  constructor
  · intro h m i
    exact (toPrime.symm.summable_iff
      (f := fun k : Freq => weight k ^ m * ‖a k i‖)).mp (h m i)
  · intro h m i
    exact (toPrime.symm.summable_iff
      (f := fun k : Freq => weight k ^ m * ‖a k i‖)).mpr (h m i)

/-- Weighted ℓ¹ seminorms, restricted to the rapidly decreasing class when used topologically. -/
def moment (m : ℕ) (i : Fin 3) (a : Coeff) : ℝ :=
  ∑' k : Freq, weight k ^ m * ‖a k i‖
def arithmeticMoment (m : ℕ) (i : Fin 3) (b : ArithmeticCoeff) : ℝ :=
  ∑' g : PrimeIndex, weight (valuation g) ^ m * ‖b g i‖

@[simp] theorem arithmeticMoment_toArithmetic (m : ℕ) (i : Fin 3) (a : Coeff) :
    arithmeticMoment m i (toArithmetic a) = moment m i a :=
  toPrime.symm.tsum_eq (fun k : Freq => weight k ^ m * ‖a k i‖)

@[simp] theorem toArithmetic_sub (a b : Coeff) : toArithmetic (a-b) = toArithmetic a - toArithmetic b := rfl

/-- Convergence for every weighted seminorm, for nets with an arbitrary source filter. -/
def MomentConverges {ι : Type*} (l : Filter ι) (u : ι → Coeff) (a : Coeff) : Prop :=
  ∀ m i, Tendsto (fun x => moment m i (u x - a)) l (𝓝 0)
def ArithmeticMomentConverges {ι : Type*} (l : Filter ι) (u : ι → ArithmeticCoeff)
    (a : ArithmeticCoeff) : Prop :=
  ∀ m i, Tendsto (fun x => arithmeticMoment m i (u x - a)) l (𝓝 0)

theorem arithmeticMomentConverges_iff {ι : Type*} (l : Filter ι) (u : ι → Coeff) (a : Coeff) :
    ArithmeticMomentConverges l (fun x => toArithmetic (u x)) (toArithmetic a) ↔
      MomentConverges l u a := by
  simp only [ArithmeticMomentConverges, MomentConverges, ← toArithmetic_sub,
    arithmeticMoment_toArithmetic]

def ArithmeticSolenoidal (b : ArithmeticCoeff) : Prop :=
  ∀ g : PrimeIndex, ∑ i : Fin 3, ((valuation g i : ℤ) : ℂ) * b g i = 0

def ArithmeticReality (b : ArithmeticCoeff) : Prop :=
  ∀ (g : PrimeIndex) (i : Fin 3), b (g⁻¹) i = star (b g i)

def ArithmeticMeanZero (b : ArithmeticCoeff) : Prop := ∀ i, b 1 i = 0

theorem arithmeticSolenoidal_iff (a : Coeff) :
    ArithmeticSolenoidal (toArithmetic a) ↔ SingularClosure.SpectralSolenoidal a := by
  constructor
  · intro h k
    simpa only [toArithmetic, valuation_toPrime] using h (toPrime k)
  · intro h g
    exact h (valuation g)

theorem arithmeticReality_iff (a : Coeff) :
    ArithmeticReality (toArithmetic a) ↔ SingularClosure.SpectralReality a := by
  constructor
  · intro h k i
    simpa only [toArithmetic, valuation_inv, valuation_toPrime] using h (toPrime k) i
  · intro h g i
    simpa only [toArithmetic, valuation_inv] using h (valuation g) i

theorem arithmeticMeanZero_iff (a : Coeff) :
    ArithmeticMeanZero (toArithmetic a) ↔ SingularClosure.SpectralMeanZero a := by
  simp only [ArithmeticMeanZero, SingularClosure.SpectralMeanZero, toArithmetic, valuation_one]

end
end Emperor
