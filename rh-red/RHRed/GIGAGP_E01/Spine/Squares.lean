import RHRed.GIGAGP_E01.Spine.Definitions
import New.Exchange.CostOfSquares

/-!
GIGA_GP E01 · Squares
Adapted from the New/ sources in the compact GRH proof by Levent Alpöge
with Claude, copyright 2026 Anthropic, PBC. Licensed under Apache 2.0.
Source revision 3038dd369aadc77de952249f68bc0b729c222e5c, attack-on-stokes.
The E01 variants keep pointwise bounds and a common comparison scalar.
-/

set_option autoImplicit true

-- New/Exchange/CostOfSquares.lean. Change the cost predicate itself.
namespace Data
open Finset Fintype Modulus MulChar
variable {P} {D : Data P} {n n' N : ℕ} {c c' : D.MFoldTwist → ℂ}

variable (D n c) in
def GPSquares := ∀ θ, D.GPFit θ → D.GPLocal ((n : ℝ) * (2 * (D.t : ℝ))) fun i ↦
  (‖c (θ i) / c 1‖ ^ 2 :)⁻¹

lemma GPSquares.mul (h : D.GPSquares n c) (h' : D.GPSquares n' c') (e : n + n' ≤ N) :
    D.GPSquares N (c * c') := by
  intro θ o
  refine o.local_of_level ((h θ o).mul (h' θ o)) ?_ ?_
  · rw [← add_mul, ← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast e) (by positivity)
  · intro i _
    exact ⟨0, by simp [field]⟩

lemma GPSquares.of_norm_sq_eq_mul_card_zpow e C (k : ℤ) (h : ∀ ϑ, ‖c ϑ‖ ^ 2 =
    C * card (D.𝔪 ϑ e).ResRing ^ k) : D.GPSquares 0 c := by
  intro θ o
  have h1 : D.GPLocal 0 1 := by intro i; simp
  refine o.local_of_level h1 (by simp) ?_
  intro i hi
  exact ⟨-k, by simp_all [div_pow, card_𝔪, mul_zpow, field, twist_one_spec]⟩

lemma GPSquares.one : D.GPSquares 0 1 :=
  .of_norm_sq_eq_mul_card_zpow 0 1 0 (by simp)

lemma gp_tame_square (p : D.Pair) (r : p.IsRamified) e [NeZero e] (n :
  D.LiftIndex) : (∀ ϑ : D.MFoldTwist, IsTameFor (D.𝔪 ϑ e)
  (p.ν * ϑ.toAutChar ^ n.1)⁻¹ (p.c ·) (charOfTamePart _ (p.ψ * ϑ.ψ ^ n.1))⁻¹) ∧ ∀ {c C}, (∀ ϑ :
  D.MFoldTwist, ‖c ϑ‖ ^ 2 = C * lValueProd (D.𝔪 ϑ e).places (p.ν * ϑ.toAutChar ^ n.1)⁻¹ p.z) →
  D.GPSquares 1 c := ⟨fun ϑ ↦ by simpa [Pi.neg_def] using! (isTameFor_of_hasWeight
  _ (p.hasWeight.mul (ϑ.powTwist n).hasWeight) r).inv, fun h θ o ↦ o.local_of_level
  (GPLocal.prod (s := Icc 1 p.z) (c := fun _ ↦ (↑(2 : ℕ) : ℝ) * 1)
    fun z _ ↦ (o.ratio n (p.lowerPoint z) 1 r).pow 2) (by simp [field,
  p.7.2]) fun ι _ ↦ ⟨-p.z ^ 2, have := p.lValueProd_eq 1 ((θ ι).powTwist n)
  by simp_all [div_pow, twist_one_spec, MFoldTwist.powTwist, TameChar.pow, places_modulus_eq_union]
     simp_all [field, sq, zpow_mul, pow_mul]⟩⟩

end Data
