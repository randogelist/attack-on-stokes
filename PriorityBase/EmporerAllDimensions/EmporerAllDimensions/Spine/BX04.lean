import EmporerAllDimensions.Spine.Core
import Spine.Bridges.D2_TORUS
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-!
BX04, formulas (11) and (12). The finite carry geometry and the algebraic
identities of the explicit constants are independent of summability.
The integral evaluation, agreement with physical multiplication, weighted
Young estimates and absolute tails remain analytic obligations. In particular
the definition by totalized series alone asserts no convergence.
-/

namespace EmporerAllDimensions.BX04

noncomputable section

open scoped BigOperators ComplexConjugate

/-- Digits 0, 1, 2 represent the integer carries −1, 0, 1. -/
abbrev Carry (b : ℕ) := Fin b → Fin 3

def value (c : Fin 3) : ℤ := (c.val : ℤ) - 1

theorem carry_card (b : ℕ) : Fintype.card (Carry b) = 3 ^ b := by
  simp [Carry, Fintype.card_fun]

def inCell (s : ℝ) : Prop := -(1 / 2 : ℝ) ≤ s ∧ s < (1 / 2 : ℝ)

def chooseDigit (z : ℝ) : Fin 3 :=
  if z < -(1 / 2 : ℝ) then 0 else if z < (1 / 2 : ℝ) then 1 else 2

theorem chooseDigit_spec {s t : ℝ} (hs : inCell s) (ht : inCell t) :
    inCell (s + t - (value (chooseDigit (s + t)) : ℝ)) := by
  rcases hs with ⟨hs₁, hs₂⟩
  rcases ht with ⟨ht₁, ht₂⟩
  unfold inCell chooseDigit
  split_ifs <;> constructor <;>
    norm_num [show value 0 = -1 by decide, show value 1 = 0 by decide,
      show value 2 = 1 by decide] <;> linarith

theorem digit_unique {z : ℝ} {c d : Fin 3}
    (hc : inCell (z - (value c : ℝ))) (hd : inCell (z - (value d : ℝ))) :
    c = d := by
  rcases hc with ⟨hc₁, hc₂⟩
  rcases hd with ⟨hd₁, hd₂⟩
  have h₁ : (value c : ℝ) - value d < 1 := by linarith
  have h₂ : (value d : ℝ) - value c < 1 := by linarith
  have h₃ : value c - value d < 1 := by exact_mod_cast h₁
  have h₄ : value d - value c < 1 := by exact_mod_cast h₂
  unfold value at h₃ h₄
  apply Fin.ext
  omega

/-- The half-open convention settles all boundary ties. -/
theorem unique_carry {b : ℕ} (s t : Residual b)
    (hs : ∀ i, inCell (s i)) (ht : ∀ i, inCell (t i)) :
    ∃! c : Carry b, ∀ i, inCell (s i + t i - (value (c i) : ℝ)) := by
  refine ⟨fun i => chooseDigit (s i + t i), fun i => chooseDigit_spec (hs i) (ht i), ?_⟩
  intro d hd
  funext i
  exact digit_unique (hd i) (chooseDigit_spec (hs i) (ht i))

/-- Insert the carry only in the Euclidean coordinates. -/
def shift (a : ℕ) {b : ℕ} (c : Carry b) : Lattice (a + b) :=
  fun i => if h : i.val < a then 0 else
    value (c ⟨i.val - a, by have := i.isLt; omega⟩)

theorem shift_periodic (a : ℕ) (c : Carry 0) : shift a c = 0 := by
  funext i
  have hi : i.val < a := by simpa using i.isLt
  simp [shift, hi]

theorem output_iff {a b : ℕ} (K k h : Lattice (a + b)) (c : Carry b) :
    k + h + shift a c = K ↔ h = K - k - shift a c := by
  constructor
  · intro he
    funext i
    have hh := congrFun he i
    simp only [Pi.add_apply, Pi.sub_apply] at hh ⊢
    omega
  · rintro rfl
    funext i
    simp only [Pi.add_apply, Pi.sub_apply]
    omega

/-- Fourier integral on the positive half interval in closed form. -/
def J (t : ℤ) : ℂ :=
  if t = 0 then 1 / 2
  else ((-1 : ℂ) ^ t - 1) / (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))

def positiveQuotient (p q : ℤ) : ℂ :=
  (-1 : ℂ) ^ q * (J p - J (p - q)) / (2 * (Real.pi : ℂ) * Complex.I * (q : ℂ))

def positiveKernel (p q : ℤ) : ℂ :=
  if q = 0 then
    if p = 0 then 1 / 8 else positiveQuotient 0 p
  else positiveQuotient p q

theorem positiveKernel_swap_zero (p : ℤ) :
    positiveKernel p 0 = positiveKernel 0 p := by
  by_cases hp : p = 0 <;> simp [positiveKernel, hp]

def mass (p q : ℤ) : ℂ := if p = 0 ∧ q = 0 then 1 else 0

def scalarKernel (c : Fin 3) (p q : ℤ) : ℂ :=
  if c = 0 then conj (positiveKernel p q)
  else if c = 1 then mass p q - positiveKernel p q - conj (positiveKernel p q)
  else positiveKernel p q

theorem scalarKernel_zero :
    scalarKernel 0 0 0 = 1 / 8 ∧ scalarKernel 1 0 0 = 3 / 4 ∧
    scalarKernel 2 0 0 = 1 / 8 := by
  norm_num [scalarKernel, positiveKernel, mass, map_div₀, Complex.conj_ofNat 8,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]

theorem scalarKernel_sum (p q : ℤ) :
    ∑ c : Fin 3, scalarKernel c p q = mass p q := by
  rw [Fin.sum_univ_three]
  simp [scalarKernel, show (1 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  <;> ring

def kernel {b : ℕ} (c : Carry b) (p q : Lattice b) : ℂ :=
  ∏ i : Fin b, scalarKernel (c i) (p i) (q i)

theorem kernel_empty (c : Carry 0) (p q : Lattice 0) : kernel c p q = 1 := by
  simp [kernel]

/-- Summing over the output cells gives exactly the unpartitioned kernel. -/
theorem kernel_sum {b : ℕ} (p q : Lattice b) :
    ∑ c : Carry b, kernel c p q = ∏ i : Fin b, mass (p i) (q i) := by
  have h := Fintype.prod_sum (κ := fun _ : Fin b => Fin 3)
    (fun (i : Fin b) (j : Fin 3) => scalarKernel j (p i) (q i))
  simp only [scalarKernel_sum] at h
  exact h.symm

/-- Formula (11), eliminating the second cell index by output_iff. -/
def product {a b : ℕ} (A D : ScalarArray a b) : ScalarArray a b :=
  fun K r => ∑ c : Carry b, ∑' k : Lattice (a + b), ∑' n : Lattice b, ∑' l : Lattice b,
    A k n * D (K - k - shift a c) l * kernel c (r - n) (r - l)

private theorem sum_empty_carry (f : Carry 0 → ℂ) :
    ∑ c : Carry 0, f c = f (fun _ => 0) := by
  apply Finset.sum_eq_single
  · intro c _ h
    exact (h (Subsingleton.elim _ _)).elim
  · intro h
    exact (h (Finset.mem_univ _)).elim

private theorem tsum_empty_index (r : Lattice 0) (f : Lattice 0 → ℂ) :
    ∑' n : Lattice 0, f n = f r := by
  apply tsum_eq_single
  intro n h
  exact (h (Subsingleton.elim _ _)).elim

/-- The periodic specialization is the usual lattice convolution. -/
theorem product_periodic {a : ℕ} (A D : ScalarArray a 0) (K : Lattice a) (r : Lattice 0) :
    product (a := a) (b := 0) A D K r =
      ∑' k : Lattice a, A k r * D (K - k) r := by
  unfold product
  rw [sum_empty_carry]
  refine tsum_congr fun k => ?_
  rw [tsum_empty_index r, tsum_empty_index r, kernel_empty, shift_periodic, sub_zero, mul_one]

open UnitAddTorus AttackOnStokes.Bridges.D2_TORUS

/-- Agreement with multiplication of the two reconstructed periodic fields. -/
theorem periodic_physical_product {a : ℕ} (A D : ScalarArray a 0) (r : Lattice 0)
    (hA : Summable (fun k => ‖A k r‖)) (hD : Summable (fun k => ‖D k r‖))
    (K : Lattice a) :
    product (a := a) (b := 0) A D K r =
      mFourierCoeff (wave (fun k => A k r) * wave (fun k => D k r) : C(Torus a, ℂ)) K := by
  rw [product_periodic, product_coefficient (c := fun k => A k r) hA]
  apply tsum_congr
  intro k
  rw [coefficient_wave (c := fun p => D p r) hD]

end

end EmporerAllDimensions.BX04
