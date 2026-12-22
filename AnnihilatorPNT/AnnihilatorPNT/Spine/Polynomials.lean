import AnnihilatorPNT.Spine.Limits
import AnnihilatorPNT.Spine.Harmonic

set_option autoImplicit false

noncomputable section

open Filter MvPolynomial
open scoped Topology

namespace AnnihilatorPNT

theorem oddZeta_eq_riemannZeta (k : ℕ) :
    (oddZeta k : ℂ) = riemannZeta ((2 * k + 3 : ℕ) : ℂ) := by
  rw [zeta_nat_eq_tsum_of_gt_one (k := 2 * k + 3) (by omega)]
  simp only [oddZeta, Complex.ofReal_tsum, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_pow, Complex.ofReal_natCast]

abbrev Poly := MvPolynomial ℕ ℚ

def Nonconstant (P : Poly) : Prop := ∀ q : ℚ, P ≠ C q

def harmonicPhase (P : Poly) (r : ℕ) : ℝ := aeval (harmonic r) P

def zetaValue (P : Poly) : ℝ := aeval oddZeta P

/-- All input variables are evaluated at the same prime. Multiplication by X k
uses the convergent harmonic series in one term and its scaled tail in the other. -/
theorem harmonic_polynomial_rate (P : Poly) :
    Phase (harmonicPhase P) (zetaValue P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [Phase, harmonicPhase, zetaValue, aeval_C, sub_self, mul_zero]
    exact tendsto_const_nhds
  | add P Q hp hq =>
    have h := Filter.Tendsto.add hp hq
    rw [add_zero] at h
    refine h.congr' (Eventually.of_forall fun r => ?_)
    simp only [harmonicPhase, zetaValue, map_add]
    <;> ring
  | mul_X P k hp =>
    have hh := Filter.Tendsto.mul hp (harmonic_tendsto k)
    have ht := (harmonic_rate k).const_mul (zetaValue P)
    have h := hh.add ht
    rw [zero_mul, mul_zero, add_zero] at h
    refine h.congr' (Eventually.of_forall fun r => ?_)
    simp only [harmonicPhase, zetaValue, map_mul, aeval_X]
    <;> ring

def AllVanish (s : Family) : Prop :=
  ∀ P : Poly, Nonconstant P → Response s (harmonicPhase P) 0

def AvoidIntegerValue (s : Family) : Prop :=
  ∀ P : Poly, Nonconstant P → ¬ Response s (harmonicPhase P) (Real.log 2 / 3)

theorem irrational_of_independence (hi : AlgebraicIndependent ℚ oddZeta)
    {P : Poly} (hP : Nonconstant P) : Irrational (zetaValue P) := by
  rintro ⟨q, hq⟩
  apply hP q
  apply (algebraicIndependent_iff_injective_aeval.mp hi)
  rw [aeval_C]
  simpa [zetaValue] using hq.symm

theorem independence_implies_vanishing {s : Family}
    (hv : LinearEquidistribution) (hs : Thin s)
    (hi : AlgebraicIndependent ℚ oddZeta) : AllVanish s := by
  intro P hP
  exact irrational_response hv hs (harmonic_polynomial_rate P) (irrational_of_independence hi hP)

theorem vanishing_implies_avoidance {s : Family} (h : AllVanish s) :
    AvoidIntegerValue s := by
  intro P hP hd
  exact log_third_ne (tendsto_nhds_unique hd (h P hP))

theorem nonconstant_of_relation {P : Poly} (hn : P ≠ 0) (hz : aeval oddZeta P = 0) :
    Nonconstant P := by
  intro q he
  rw [he, aeval_C] at hz
  have hq' : (q : ℝ) = 0 := by simpa using hz
  have hq : q = 0 := by exact_mod_cast hq'
  exact hn (by rw [he, hq, map_zero])

/-- The converse uses only ordinary mass and the excluded mass estimate.
Every nonzero relation would give the integer response at phase zero. -/
theorem avoidance_implies_independence {s : Family}
    (hm : Mass) (hs : Thin s) (h : AvoidIntegerValue s) :
    AlgebraicIndependent ℚ oddZeta := by
  apply algebraicIndependent_iff.mpr
  intro P hz
  by_contra hn
  have hp := nonconstant_of_relation hn hz
  have hr := harmonic_polynomial_rate P
  have hzero : zetaValue P = ((0 : ℤ) : ℝ) := by simpa [zetaValue] using hz
  rw [hzero] at hr
  exact h P hp (integer_response hm hs hr)

end AnnihilatorPNT

end
