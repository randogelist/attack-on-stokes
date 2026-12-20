import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Recognition

/-!
# WX-03. Logarithmic coefficients for functions on the unit group

Fourier expansion uses the primitive coefficient sequence of every
character. This retains the local factors at primes dividing the
common level. At a prime in a unit class the resulting linear map is
evaluation on that class, for every input function.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03.ClassCoefficients

open DirichletCharacter
open scoped Classical

variable {n : ℕ} [NeZero n]

def onUnits (χ : DirichletCharacter ℂ n) (u : (ZMod n)ˣ) : ℂ := χ u.val

private def extend (F : (ZMod n)ˣ → ℂ) (x : ZMod n) : ℂ :=
  if h : IsUnit x then F h.unit else 0

private theorem extend_char (χ : DirichletCharacter ℂ n) (x : ZMod n) :
    extend (onUnits χ) x = χ x := by
  by_cases hx : IsUnit x
  · simp [extend, hx, onUnits]
  · rw [extend, dif_neg hx, MulChar.map_nonunit _ hx]

def canonical (χ : DirichletCharacter ℂ n) := Label.ofPrimitive (Cyclotomic.factor χ)

private def kernel (x : ZMod n) (m : ℕ) :=
  ∑ χ : DirichletCharacter ℂ n, (χ⁻¹) x * (canonical χ).coeff m

def coeff (n : ℕ) [NeZero n] : ((ZMod n)ˣ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun F m := (∑ x : ZMod n, extend F x * kernel x m) / (n.totient : ℂ)
  map_add' F G := by
    have he (x : ZMod n) : extend (F + G) x = extend F x + extend G x := by
      by_cases h : IsUnit x <;> simp [extend, h]
    funext m
    simp only [he, add_mul, Finset.sum_add_distrib, add_div, Pi.add_apply]
  map_smul' c F := by
    have he (x : ZMod n) : extend (c • F) x = c * extend F x := by
      by_cases h : IsUnit x <;> simp [extend, h]
    funext m
    simp only [he, mul_assoc, ← Finset.mul_sum, mul_div_assoc, RingHom.id_apply,
      Pi.smul_apply, smul_eq_mul]

private theorem size_ne (n : ℕ) [NeZero n] : (n.totient : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos n)).ne'

theorem character (χ : DirichletCharacter ℂ n) :
    coeff n (onUnits χ) = (canonical χ).coeff := by
  funext m
  change (∑ x : ZMod n, extend (onUnits χ) x * kernel x m) / (n.totient : ℂ) = _
  simp only [extend_char, kernel, Finset.mul_sum, ← mul_assoc, ← MulChar.mul_apply]
  rw [Finset.sum_comm, Finset.sum_eq_single χ]
  · rw [← Finset.sum_mul, mul_inv_cancel, MulChar.sum_one_eq_card_units,
      ZMod.card_units_eq_totient, mul_div_cancel_left₀ _ (size_ne n)]
  · intro ψ _ hψ
    have hne : χ * ψ⁻¹ ≠ 1 := fun h => hψ (mul_inv_eq_one.mp h).symm
    rw [← Finset.sum_mul, MulChar.sum_eq_zero_of_ne_one hne, zero_mul]
  · simp

private theorem canonical_prime (χ : DirichletCharacter ℂ n) {p : ℕ}
    (hp : p.Prime) (hu : IsUnit (p : ZMod n)) : (canonical χ).coeff p = χ p := by
  rw [Label.coeff_prime _ hp, ← (canonical χ).raise_apply χ.conductor_dvd_level hu]
  change changeLevel χ.conductor_dvd_level χ.primitiveCharacter p = _
  rw [χ.changeLevel_primitiveCharacter]

private theorem kernel_prime {p : ℕ} (hp : p.Prime) (hu : IsUnit (p : ZMod n))
    {x : ZMod n} (hx : IsUnit x) :
    kernel x p = if x = p then (n.totient : ℂ) else 0 := by
  have he (χ : DirichletCharacter ℂ n) : (χ⁻¹) x = χ (x⁻¹) := by
    obtain ⟨u, rfl⟩ := hx
    rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]
  unfold kernel
  have hc (χ : DirichletCharacter ℂ n) := canonical_prime χ hp hu
  simp only [he, hc]
  have hsum := sum_char_inv_mul_char_eq ℂ hx p
  by_cases h : x = (p : ZMod n)
  · simpa only [if_pos h] using hsum
  · simpa only [if_neg h] using hsum

theorem at_prime (F : (ZMod n)ˣ → ℂ) {p : ℕ} (hp : p.Prime) (u : (ZMod n)ˣ)
    (hu : (p : ZMod n) = u.val) : coeff n F p = F u := by
  have hv : IsUnit (p : ZMod n) := by rw [hu]; exact u.isUnit
  change (∑ x : ZMod n, extend F x * kernel x p) / (n.totient : ℂ) = _
  rw [Finset.sum_eq_single (p : ZMod n)]
  · rw [kernel_prime hp hv hv, if_pos rfl, mul_div_cancel_right₀ _ (size_ne n), extend, dif_pos hv]
    exact congrArg F (Units.ext hu)
  · intro x _ hne
    by_cases hx : IsUnit x
    · rw [kernel_prime hp hv hx, if_neg hne, mul_zero]
    · rw [extend, dif_neg hx, zero_mul]
  · simp

theorem prime_for (u : (ZMod n)ˣ) :
    ∃ p : ℕ, p.Prime ∧ ∀ F, coeff n F p = F u := by
  obtain ⟨p, _, hp, he⟩ := Nat.forall_exists_prime_gt_and_eq_mod u.isUnit 0
  exact ⟨p, hp, fun F => at_prime F hp u he⟩

theorem full_log (a : Label) (hd : a.q ∣ n) (hf : a.Full) :
    EulerLog (coeff n (onUnits (a.raise hd))) a.value := by
  let _ : NeZero a.q := a.nz
  rw [character]
  have ha := (canonical (a.raise hd)).eulerLog
  refine ⟨ha.unit_coeff, fun s hs => ⟨(ha.right s hs).1, ?_⟩⟩
  have h1 : s ≠ 1 := by intro h; rw [h, Complex.one_re] at hs; exact lt_irrefl _ hs
  refine (a.value_of_full hf h1).trans ?_
  rw [← (ha.right s hs).2]
  change a.core.value s = (Cyclotomic.factor (changeLevel hd a.χ)).value s
  exact congrArg (fun D : TheEndOfRH.PrimitiveDirichletFactor => D.value s)
    (Cyclotomic.factor_raise hd a.χ).symm

end Secondgen.Admission.OddURH.WX03.ClassCoefficients

end
