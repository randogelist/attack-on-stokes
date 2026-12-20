import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX03Rational
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Countable.Basic

/-!
# WX-03. Dirichlet presentations at different moduli

Record the original modulus as well as the primitive character. Lifting
to a common level will recover the latter. It can hide deleted factors,
which we test at the original modulus.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX03

open TheEndOfRH DirichletCharacter ArithmeticFunction
open scoped Classical

structure Label where
  q : ℕ
  nz : NeZero q
  χ : DirichletCharacter ℂ q

namespace Label

instance : Countable Label := by
  let f : (Σ q : {n : ℕ // n ≠ 0}, DirichletCharacter ℂ q.val) → Label :=
    fun a => ⟨a.1.val, ⟨a.1.property⟩, a.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨q, hq, χ⟩
    exact ⟨⟨⟨q, hq.out⟩, χ⟩, rfl⟩
  exact hf.countable

def ofPrimitive (D : PrimitiveDirichletFactor) : Label := ⟨D.modulus, D.nonzero, D.character⟩

variable (a : Label)

def value : ℂ → ℂ :=
  letI : NeZero a.q := a.nz
  a.χ.LFunction

def core : PrimitiveDirichletFactor := @Cyclotomic.factor a.q a.nz a.χ

theorem regular : DifferentiableOn ℂ a.value ({1}ᶜ : Set ℂ) := by
  let _ : NeZero a.q := a.nz
  exact fun s hs => (a.χ.differentiableAt_LFunction s (Or.inl hs)).differentiableWithinAt

theorem core_ofPrimitive (D : PrimitiveDirichletFactor) : (ofPrimitive D).core = D :=
  Cyclotomic.factor_self D

/-- Every Euler factor absent at the presentation level was already
absent at the conductor. This can hold for an imprimitive presentation. -/
def Full : Prop := ∀ p ∈ a.q.primeFactors, a.χ.primitiveCharacter p = 0

def correction (s : ℂ) : ℂ :=
  ∏ p ∈ a.q.primeFactors, (1 - a.χ.primitiveCharacter p * (p : ℂ) ^ (-s))

theorem decompose {s : ℂ} (hs : s ≠ 1) :
    a.value s = a.core.value s * a.correction s := by
  let _ : NeZero a.q := a.nz
  let _ : NeZero a.χ.conductor := ⟨a.χ.conductor_ne_zero⟩
  have he := LFunction_changeLevel a.χ.conductor_dvd_level a.χ.primitiveCharacter (Or.inr hs)
  rw [a.χ.changeLevel_primitiveCharacter] at he
  exact he

theorem value_of_full (h : a.Full) {s : ℂ} (hs : s ≠ 1) : a.value s = a.core.value s := by
  have hc : a.correction s = 1 :=
    Finset.prod_eq_one fun p hp => by rw [h p hp, zero_mul, sub_zero]
  rw [a.decompose hs, hc, mul_one]

theorem correction_entire : Differentiable ℂ a.correction := by
  unfold correction
  refine Differentiable.fun_finsetProd ?_
  intro p hp z
  have hn : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiableAt_const _).sub
    ((differentiableAt_const _).mul (differentiableAt_id.neg.const_cpow (Or.inl hn)))

/-- A single genuine deletion forces the entire correction to have a zero. -/
theorem full_of_no_zeros (h : ∀ s, a.correction s ≠ 0) : a.Full := by
  intro p hp
  by_contra hn
  have hq := (Nat.prime_of_mem_primeFactors hp).one_lt
  have hc : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hl : Complex.log (p : ℂ) ≠ 0 := by
    intro he
    have hh := Complex.exp_log hc
    rw [he, Complex.exp_zero] at hh
    exact (show (p : ℂ) ≠ 1 by exact_mod_cast hq.ne') hh.symm
  apply h (Complex.log (a.χ.primitiveCharacter p) / Complex.log (p : ℂ))
  unfold correction
  apply Finset.prod_eq_zero hp
  rw [Complex.cpow_def_of_ne_zero hc, mul_neg, mul_div_cancel₀ _ hl,
    Complex.exp_neg, Complex.exp_log hn, mul_inv_cancel₀ hn, sub_self]

def coeff (n : ℕ) : ℂ := a.χ n * (vonMangoldt n : ℂ) / (Real.log n : ℂ)

theorem coeff_prime {p : ℕ} (hp : p.Prime) : a.coeff p = a.χ p := by
  have hl : (Real.log p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.one_lt)).ne'
  rw [coeff, vonMangoldt_apply_prime hp, mul_div_cancel_right₀ _ hl]

/-- A normalized logarithm, so equality of products recovers the sum
of the character values at each prime without a choice of branch. -/
theorem eulerLog : EulerLog a.coeff a.value where
  unit_coeff := by simp [coeff]
  right := by
    let _ : NeZero a.q := a.nz
    intro s hs
    refine ⟨LSeriesSummable_of_bounded_of_one_lt_re (m := 1) ?_ hs, ?_⟩
    · intro n hn
      by_cases he : n = 1
      · simp [he, coeff]
      have hlog := Real.log_pos (show (1 : ℝ) < n by exact_mod_cast (show 1 < n by omega))
      simp only [coeff, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg vonMangoldt_nonneg, abs_of_pos hlog, div_le_iff₀ hlog]
      exact mul_le_mul (a.χ.norm_le_one _) vonMangoldt_le_log vonMangoldt_nonneg zero_le_one
    · change a.χ.LFunction s = _
      rw [a.χ.LFunction_eq_LSeries hs]
      exact (a.χ.LSeries_eq_exp_LSeries hs).symm

def raise {M : ℕ} (h : a.q ∣ M) : DirichletCharacter ℂ M := changeLevel h a.χ

theorem raise_apply {M p : ℕ} (h : a.q ∣ M) (hu : IsUnit (p : ZMod M)) :
    a.raise h p = a.χ p := by
  have hc : IsCoprime (p : ℤ) M := by
    rw [isCoprime_comm, ← ZMod.coe_int_isUnit_iff_isCoprime, Int.cast_natCast]
    exact hu
  simpa only [raise, Int.cast_natCast] using changeLevel_eq_cast_of_dvd' a.χ h hc

private theorem primitive_ext {m n M : ℕ} [NeZero m] [NeZero n] [NeZero M]
    (χ : DirichletCharacter ℂ m) (ψ : DirichletCharacter ℂ n)
    (hχ : χ.IsPrimitive) (hψ : ψ.IsPrimitive) (dm : m ∣ M) (dn : n ∣ M)
    (he : changeLevel dm χ = changeLevel dn ψ) :
    (⟨m, inferInstance, χ, hχ⟩ : PrimitiveDirichletFactor) = ⟨n, inferInstance, ψ, hψ⟩ := by
  have hm : m = n := by
    have hc := congrArg DirichletCharacter.conductor he
    rwa [conductor_changeLevel, conductor_changeLevel, (isPrimitive_def _).mp hχ,
      (isPrimitive_def _).mp hψ] at hc
  subst m
  have hh : χ = ψ := changeLevel_injective dn he
  subst χ
  rfl

theorem core_eq {b : Label} {M : ℕ} [NeZero M] (ha : a.q ∣ M) (hb : b.q ∣ M)
    (he : a.raise ha = b.raise hb) : a.core = b.core := by
  let _ : NeZero a.q := a.nz
  let _ : NeZero b.q := b.nz
  let _ : NeZero a.χ.conductor := ⟨a.χ.conductor_ne_zero⟩
  let _ : NeZero b.χ.conductor := ⟨b.χ.conductor_ne_zero⟩
  refine primitive_ext a.χ.primitiveCharacter b.χ.primitiveCharacter
    a.χ.primitiveCharacter_isPrimitive b.χ.primitiveCharacter_isPrimitive
    (a.χ.conductor_dvd_level.trans ha) (b.χ.conductor_dvd_level.trans hb) ?_
  rw [changeLevel_trans _ a.χ.conductor_dvd_level ha,
    changeLevel_trans _ b.χ.conductor_dvd_level hb,
    changeLevel_primitiveCharacter, changeLevel_primitiveCharacter]
  exact he

end Label

namespace Cyclotomic

theorem factor_raise {n M : ℕ} [NeZero n] [NeZero M] (h : n ∣ M)
    (χ : DirichletCharacter ℂ n) : factor (changeLevel h χ) = factor χ := by
  let a : Label := ⟨M, inferInstance, changeLevel h χ⟩
  let b : Label := ⟨n, inferInstance, χ⟩
  exact a.core_eq (b := b) (dvd_refl M) h (changeLevel_self (changeLevel h χ))

end Cyclotomic

end Secondgen.Admission.OddURH.WX03

end
