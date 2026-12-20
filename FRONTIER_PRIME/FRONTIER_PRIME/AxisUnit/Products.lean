import FRONTIER_PRIME.AxisUnit.EulerNonzero
import FRONTIER_PRIME.AxisUnit.GenusFactor
import FRONTIER_PRIME.AxisUnit.Reflection
import FRONTIER_PRIME.AxisUnit.Weierstrass

/-! Classical product inputs. These are explicit propositions. Neither assumes
a logarithmic derivative, a Poisson sum, a unit identity or a zero-line law. -/

noncomputable section
namespace FrontierPrime.AU
open Filter TheEndOfRH UC
open scoped Topology
set_option autoImplicit false

def rightHalf : Set ℂ := {z | 1 < z.re}

theorem right_open : IsOpen rightHalf :=
  (isOpen_Ioi : IsOpen (Set.Ioi (1 : ℝ))).preimage Complex.continuous_re

theorem sample_right {j : ℕ} (hj : 1 ≤ j) : 2 * (j : ℂ) ∈ rightHalf := by
  have hj' : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  change 1 < (2 * (j : ℂ)).re
  rw [show (2 * (j : ℂ)).re = 2 * (j : ℝ) by simp [Complex.mul_re]]
  linarith

/-- Rational-prime Euler factorization of the ideal-counting Dirichlet series.
Ramified primes are included with the actual number of primes and inertia degree. -/
def EulerProduct (m n : ℕ) : Prop :=
  TendstoLocallyUniformlyOn (fun S : Finset ℕ => fun z => ∏ q ∈ S, eulerFactor m n q z)
    (NumberField.dedekindZeta (ES.KField m n)) atTop rightHalf

def exponential (A B z : ℂ) : ℂ := Complex.exp (A + z * B)

variable {m n : ℕ} {F : DedekindContinuation (ES.KField m n)}

/-- The product is indexed by the genuine strip zeros with analytic multiplicity.
The variable Q supplies the values at removable singularities of the completion. -/
def HadamardProduct (F : DedekindContinuation (ES.KField m n)) : Prop :=
  ∃ (Q : ℂ → ℂ) (A B : ℂ),
    (∀ z : ℂ, 0 < z.re → z ≠ 1 →
      Q z = completed (rCount m n) (cCount m n) (ES.logDiscK m n) F.value z) ∧
    (∀ z : ℂ, Q (1 - z) = Q z) ∧
    TendstoLocallyUniformlyOn
      (fun S : Finset (ZeroIndex F) => fun z =>
        exponential A B z * ∏ i ∈ S, genusFactor (zeroValue F i) z)
      Q atTop Set.univ

theorem euler_at {j : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) (hj : 1 ≤ j)
    (h : EulerProduct m n) (F : DedekindContinuation (ES.KField m n)) :
    F.value (2 * (j : ℂ)) ≠ 0 ∧ DifferentiableAt ℂ F.value (2 * (j : ℂ)) ∧
      HasSum (eulerTerm m n j) (-(logDeriv F.value (2 * (j : ℂ))).re) := by
  have hx := sample_right hj
  have hx1 : 2 * (j : ℂ) ≠ 1 := by
    intro he
    change 1 < (2 * (j : ℂ)).re at hx
    rw [he, Complex.one_re] at hx
    exact lt_irrefl _ hx
  unfold EulerProduct at h
  have hlim := h.congr_right (g := F.value)
    (fun z hz => (F.euler_agreement z hz).symm)
  have hnz := euler_nonzero hm hn hj (L := F.value (2 * (j : ℂ))) (hlim.tendsto_at hx)
  have hf (q : ℕ) : DifferentiableOn ℂ (eulerFactor m n q) rightHalf := by
    intro z hz
    exact (euler_factor_regular hm hn q (zero_lt_one.trans (show 1 < z.re from hz))).2.differentiableWithinAt
  have hd := hasSum_logDeriv_prod right_open hx hf hlim hnz
  refine ⟨hnz, F.holomorphic.differentiableAt (isOpen_compl_singleton.mem_nhds hx1), ?_⟩
  refine (Complex.hasSum_re hd).neg.congr_fun ?_
  intro q
  change eulerTerm m n j q = -(logDeriv (eulerFactor m n q) (2 * (j : ℂ))).re
  rw [(euler_factor_at hm hn hj q).2.2, neg_neg]

theorem exponential_deriv (A B z : ℂ) :
    DifferentiableAt ℂ (exponential A B) z ∧ logDeriv (exponential A B) z = B := by
  have hb : HasDerivAt (fun w : ℂ => w * B) B z := hasDerivAt_mul_const B
  have h := (hb.const_add A).cexp
  refine ⟨h.differentiableAt, ?_⟩
  unfold exponential
  rw [logDeriv_apply, h.deriv, div_eq_iff (Complex.exp_ne_zero _), mul_comm]

end FrontierPrime.AU
end
