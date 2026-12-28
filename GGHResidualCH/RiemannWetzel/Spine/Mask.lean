import RiemannWetzel.Spine.Interpolation

/-!
BX08. Real Hermite masks on squared nodes. Each previously treated
node is protected together with its conjugate. At the target the
order must be exact, including when conjugation fixes the node.
-/

noncomputable section
namespace RiemannWetzel
open Polynomial
open scoped ComplexConjugate
set_option autoImplicit false

namespace HermiteMask

/-- The real quadratic with roots z and its conjugate. -/
def quadratic (z : ℂ) : ℝ[X] :=
  X ^ 2 - C (2 * z.re) * X + C (Complex.normSq z)

theorem quadratic_map (z : ℂ) :
    (quadratic z).map Complex.ofRealHom = (X - C z) * (X - C (conj z)) := by
  simp only [quadratic, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe]
  rw [← Complex.add_conj z, ← Complex.mul_conj z, _root_.map_add, _root_.map_mul]
  ring

/-- In the real case the quadratic would give a repeated root. Use the
linear polynomial there, and retain the other factor explicitly otherwise. -/
theorem one_factor (x : ℂ) :
    ∃ (p : ℝ[X]) (q : ℂ[X]),
      p.map Complex.ofRealHom = (X - C x) * q ∧ q.eval x ≠ 0 := by
  by_cases hx : x.im = 0
  · have hre : (x.re : ℂ) = x := Complex.ext rfl hx.symm
    refine ⟨X - C x.re, 1, ?_, by simp⟩
    rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.ofRealHom_eq_coe, hre, mul_one]
  · have hne : x ≠ conj x := by
      intro he
      have him := congrArg Complex.im he
      rw [Complex.conj_im] at him
      exact hx (by linarith)
    refine ⟨quadratic x, X - C (conj x), quadratic_map x, ?_⟩
    rw [eval_sub, eval_X, eval_C]
    exact sub_ne_zero.mpr hne

/-- The protected product is allowed to over-vanish at old real nodes.
The separation assumption is only between the target and prior orbits. -/
def protect (S : Finset ℂ) (order : ℂ → ℕ) : ℝ[X] :=
  ∏ y ∈ S, quadratic y ^ order y

theorem protect_map (S : Finset ℂ) (order : ℂ → ℕ) :
    (protect S order).map Complex.ofRealHom =
      ∏ y ∈ S, ((X - C y) * (X - C (conj y))) ^ order y := by
  simp only [protect, Polynomial.map_prod, Polynomial.map_pow, quadratic_map]

theorem protect_nonzero (S : Finset ℂ) (order : ℂ → ℕ) (x : ℂ)
    (sep : ∀ y ∈ S, x ≠ y ∧ x ≠ conj y) :
    ((protect S order).map Complex.ofRealHom).eval x ≠ 0 := by
  rw [protect_map, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro y hy
  rw [eval_pow, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C]
  exact pow_ne_zero _ (mul_ne_zero (sub_ne_zero.mpr (sep y hy).1)
    (sub_ne_zero.mpr (sep y hy).2))

end HermiteMask

open HermiteMask

/-- BX08 mask construction. Taking k = q − r gives the desired order
at the next squared node. Choosing order y = 1 + K_y leaves all old
derivatives untouched once the product factorization is applied.

The finite block can be selected after constructing V. Its size must
exceed V.natDegree + 1 as required by RootBlock.room. -/
theorem bx08_mask (S : Finset ℂ) (order : ℂ → ℕ) (x : ℂ) (k : ℕ)
    (sep : ∀ y ∈ S, x ≠ y ∧ x ≠ conj y) :
    ∃ V : ℝ[X], V ≠ 0 ∧
      (∀ y ∈ S, ((X - C y) * (X - C (conj y))) ^ order y ∣ V.map Complex.ofRealHom) ∧
      (V.map Complex.ofRealHom).rootMultiplicity x = k ∧
      ∃ L : ℂ[X], V.map Complex.ofRealHom = (X - C x) ^ k * L ∧ L.eval x ≠ 0 := by
  classical
  obtain ⟨p, q, hp, hq⟩ := one_factor x
  let V : ℝ[X] := p ^ k * protect S order
  let L : ℂ[X] := q ^ k * (protect S order).map Complex.ofRealHom
  have he : V.map Complex.ofRealHom = (X - C x) ^ k * L := by
    unfold V L
    rw [Polynomial.map_mul, Polynomial.map_pow, hp, mul_pow, mul_assoc]
  have hl : L.eval x ≠ 0 := by
    unfold L
    rw [eval_mul, eval_pow]
    exact mul_ne_zero (pow_ne_zero _ hq) (protect_nonzero S order x sep)
  have hl0 : L ≠ 0 := by
    intro hz
    exact hl (by rw [hz, eval_zero])
  have hv : V ≠ 0 := by
    intro hz
    have hm : V.map Complex.ofRealHom ≠ 0 := by
      rw [he]
      exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero x)) hl0
    exact hm (by rw [hz, Polynomial.map_zero])
  refine ⟨V, hv, ?_, ?_, L, he, hl⟩
  · intro y hy
    unfold V
    rw [Polynomial.map_mul, protect_map]
    exact dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun z => ((X - C z) * (X - C (conj z))) ^ order z) hy) _
  · have hz : L.rootMultiplicity x = 0 := rootMultiplicity_eq_zero hl
    rw [he, mul_comm, rootMultiplicity_mul_X_sub_C_pow hl0, hz, zero_add]

end RiemannWetzel
end
