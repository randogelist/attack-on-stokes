import FRONTIER10A.Spine.Limiting

/-! C04. The support calculation is finite and rational. The last theorem
separates the harmonic, pole and prime estimates from that calculation. -/
set_option autoImplicit false
namespace URHConditional.FRONTIER10A.C04

open S01Core
open scoped ComplexConjugate

def cost (S : Finset ℕ) : ℚ := ∏ i ∈ S, ((i : ℚ) + 8) / ((i : ℚ) + 3)

def accepts (S : Finset ℕ) : Bool := decide (cost S ≤ 40)

theorem accepts_iff (S : Finset ℕ) : accepts S = true ↔ cost S ≤ 40 := by
  simp [accepts]

noncomputable section

def lam (i : ℕ) : ℝ := (i : ℝ) + 11 / 2

def J (S : Finset ℕ) (z : ℂ) : ℂ :=
  ∏ i ∈ S, (z - (lam i : ℂ)) / (z + (lam i : ℂ))

def F (S : Finset ℕ) (v : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ S, (v i : ℂ) / (z + (lam i : ℂ))

def reflected (S : Finset ℕ) (v : ℕ → ℝ) (z : ℂ) : ℂ :=
  J S z * F S v (-z)

private theorem side (u : ℝ) (i : ℕ) :
    ‖(u : ℂ) * Complex.I - (lam i : ℂ)‖ =
      ‖(u : ℂ) * Complex.I + (lam i : ℂ)‖ := by
  have he : (u : ℂ) * Complex.I - (lam i : ℂ) =
      -conj ((u : ℂ) * Complex.I + (lam i : ℂ)) := by
    rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [he, norm_neg, Complex.norm_conj]

theorem reflection (S : Finset ℕ) (v : ℕ → ℝ) (u : ℝ) :
    ‖reflected S v ((u : ℂ) * Complex.I)‖ = ‖F S v ((u : ℂ) * Complex.I)‖ := by
  have hj : ‖J S ((u : ℂ) * Complex.I)‖ = 1 := by
    unfold J
    rw [Complex.norm_prod]
    refine Finset.prod_eq_one fun i _ => ?_
    have hn : (u : ℂ) * Complex.I + (lam i : ℂ) ≠ 0 := by
      intro h
      have hh : lam i = 0 := by
        simpa only [Complex.add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
          Complex.ofReal_re, zero_add, Complex.zero_re] using congrArg Complex.re h
      have hpos : 0 < lam i := by unfold lam; positivity
      exact hpos.ne' hh
    rw [norm_div, side, div_self (norm_ne_zero_iff.mpr hn)]
  have hf : F S v (-((u : ℂ) * Complex.I)) = conj (F S v ((u : ℂ) * Complex.I)) := by
    unfold F
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      Complex.conj_ofReal, Complex.conj_I, mul_neg]
  unfold reflected
  rw [norm_mul, hj, one_mul, hf, Complex.norm_conj]

theorem real_axis (S : Finset ℕ) :
    ‖J S (5/2)‖ * (cost S : ℝ) = 1 := by
  unfold cost J
  rw [Complex.norm_prod]
  push_cast
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  have h₁ : (5/2 : ℂ) - (lam i : ℂ) = -(((i : ℝ) + 3 : ℝ) : ℂ) := by
    unfold lam
    push_cast
    ring
  have h₂ : (5/2 : ℂ) + (lam i : ℂ) = (((i : ℝ) + 8 : ℝ) : ℂ) := by
    unfold lam
    push_cast
    ring
  have h3 : 0 < (i : ℝ) + 3 := by positivity
  have h8 : 0 < (i : ℝ) + 8 := by positivity
  rw [norm_div, h₁, h₂, norm_neg, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h3, abs_of_pos h8]
  field_simp <;> ring

theorem main (S : Finset ℕ) (v : ℕ → ℝ) (u : ℝ) :
    ‖reflected S v ((u : ℂ) * Complex.I)‖ = ‖F S v ((u : ℂ) * Complex.I)‖ ∧
    ‖J S (5/2)‖ * (cost S : ℝ) = 1 :=
  ⟨reflection S v u, real_axis S⟩

end

/-- h consecutive coordinates beginning at L. -/
def stripCost (L h : ℕ) : ℚ :=
  ∏ k ∈ Finset.range h, ((L : ℚ) + k + 8) / ((L : ℚ) + k + 3)

private def five (x : ℚ) : ℚ :=
  (x+3)*(x+4)*(x+5)*(x+6)*(x+7)

theorem telescope (L h : ℕ) :
    stripCost L h = five ((L : ℚ) + h) / five L := by
  have hL : 0 < five (L : ℚ) := by unfold five; positivity
  induction h with
  | zero =>
      simp [stripCost, hL.ne']
  | succ h ih =>
      rw [show stripCost L (h+1) =
          stripCost L h * (((L : ℚ) + h + 8) / ((L : ℚ) + h + 3)) by
            unfold stripCost
            rw [Finset.prod_range_succ], ih]
      push_cast
      have hd : 0 < (L : ℚ) + h + 3 := by positivity
      field_simp
      unfold five
      ring

theorem dyadic (L : ℕ) : stripCost L (L+1) ≤ 32 := by
  rw [telescope]
  have hL : 0 < five (L : ℚ) := by unfold five; positivity
  apply (div_le_iff₀ hL).mpr
  push_cast
  unfold five
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem strip_as_cost (L h : ℕ) :
    cost ((Finset.range h).image (fun k => L + k)) = stripCost L h := by
  unfold cost stripCost
  have hinj : Set.InjOn (fun k : ℕ => L + k) (↑(Finset.range h) : Set ℕ) :=
    fun _ _ _ _ he => Nat.add_left_cancel he
  rw [Finset.prod_image hinj]
  simp only [Nat.cast_add]

theorem dyadic_accepts (L : ℕ) :
    accepts ((Finset.range (L+1)).image (fun k => L+k)) = true := by
  rw [accepts_iff, strip_as_cost]
  exact (dyadic L).trans (by norm_num)

def Supported {m : ℕ} (S : Finset ℕ) (v : Fin m → ℚ) : Prop :=
  ∀ i : Fin m, i.val ∉ S → v i = 0

/-- All four quantities use the actual leading block of the row.
The factor of two in the paper cancels on both sides. -/
structure Estimates (x : Registry.Row) {m : ℕ} (v : Fin m → ℚ) : Prop where
  mass : 0 ≤ Q (fun _ => 1) v
  harmonic : 61 / 100 * Q (fun _ => 1) v ≤ Q eta v
  pole : -(13 / 4) * Q (fun _ => 1) v ≤ Q uPole v
  prime : Q (primePart x) v ≤ 141 / 10 * (x.degree : ℝ) * Q (fun _ => 1) v

theorem support_margin (x : Registry.Row) {m : ℕ} {S : Finset ℕ}
    (hm : 0 < m) (hr : Rounding x m)
    (hb : 24*x.degree + 12*x.pole ≤ x.bias) (hs : accepts S = true)
    (bounds : cost S ≤ 40 → ∀ v : Fin m → ℚ, Supported S v → Estimates x v)
    (v : Fin m → ℚ) (hv : Supported S v) :
    17 / (22 * (m : ℝ)^2) * (∑ i, (v i : ℝ)^2) ≤ (form x.code m v : ℝ) := by
  have e := bounds ((accepts_iff _).mp hs) v hv
  have hb' : 24 * (x.degree : ℝ) + 12 * (x.pole : ℝ) ≤ (x.bias : ℝ) := by
    exact_mod_cast hb
  have h₁ := mul_le_mul_of_nonneg_left e.harmonic (Nat.cast_nonneg (α := ℝ) x.bias)
  have h₂ := mul_le_mul_of_nonneg_left e.pole (Nat.cast_nonneg (α := ℝ) x.pole)
  have h₃ := mul_le_mul_of_nonneg_right hb' e.mass
  have h₄ := mul_nonneg (Nat.cast_nonneg (α := ℝ) x.degree) e.mass
  have h₅ := mul_nonneg (Nat.cast_nonneg (α := ℝ) x.pole) e.mass
  refine le_trans ?_ (rounding_margin x hm hr v)
  apply le_add_of_nonneg_left
  rw [decompose]
  linarith only [h₁, h₂, h₃, h₄, h₅, e.prime]

end URHConditional.FRONTIER10A.C04
