import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section

namespace NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel

open Polynomial

/-- The coefficient operator induced by d/dw - m on p(w) exp(j*w). -/
def expFrequencyStep (j m : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  p.derivative + Polynomial.C ((j : ℂ) - (m : ℂ)) * p

/-- At the top frequency, one elimination step is ordinary polynomial
differentiation. -/
@[simp] theorem expFrequencyStep_top (m : ℕ) (p : Polynomial ℂ) :
    expFrequencyStep m m p = p.derivative := by
  simp [expFrequencyStep]

/-- The ordinary derivative iterated more often than the polynomial
degree is zero (pinned Mathlib 4.33 theorem). -/
theorem iterate_derivative_kills (p : Polynomial ℂ) :
    (Polynomial.derivative^[p.natDegree + 1]) p = 0 := by
  apply Polynomial.iterate_derivative_eq_zero
  omega

/-- A lower-frequency coefficient operator preserves polynomial
degree, hence cannot kill a nonzero coefficient polynomial. -/
theorem expFrequencyStep_natDegree
    {j m : ℕ} (hjm : j < m) (p : Polynomial ℂ) (hp : p ≠ 0) :
    (expFrequencyStep j m p).natDegree = p.natDegree := by
  have hc : ((j : ℂ) - (m : ℂ)) ≠ 0 := by
    exact_mod_cast (ne_of_lt hjm)
  by_cases hdeg : p.natDegree = 0
  · have hder : p.derivative = 0 :=
      (Polynomial.derivative_eq_zero).2 hdeg
    simp [expFrequencyStep, hder, hc]
  · have hlt : p.derivative.natDegree < p.natDegree :=
      Polynomial.natDegree_derivative_lt hdeg
    rw [expFrequencyStep,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt]
    simp [hc]

theorem expFrequencyStep_ne_zero
    {j m : ℕ} (hjm : j < m) {p : Polynomial ℂ} (hp : p ≠ 0) :
    expFrequencyStep j m p ≠ 0 := by
  have hdeg := expFrequencyStep_natDegree hjm p hp
  by_contra hzero
  have hz : expFrequencyStep j m p = 0 := by
    simpa using hzero
  rw [hz, Polynomial.natDegree_zero] at hdeg
  by_cases hpdeg : p.natDegree = 0
  · have hder : p.derivative = 0 :=
      (Polynomial.derivative_eq_zero).2 hpdeg
    have hc : ((j : ℂ) - (m : ℂ)) ≠ 0 := by
      exact_mod_cast (ne_of_lt hjm)
    have hmul : Polynomial.C ((j : ℂ) - (m : ℂ)) * p ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hc) hp
    apply hmul
    simpa [expFrequencyStep, hder] using hz
  · omega

/-- The finite-support exponential-polynomial independence theorem,
separated as a proof obligation from its analytic use. -/
def ExpPolynomialIndependence : Prop :=
  ∀ (S : Finset ℕ) (p : ℕ → Polynomial ℂ),
    (∀ j ∈ S, p j ≠ 0) → S.Nonempty →
    ¬ ∀ w : ℂ,
      (∑ j ∈ S, (p j).eval w * Complex.exp ((j : ℂ) * w)) = 0

/-- Pointwise derivative of one polynomial-exponential frequency. -/
theorem hasDerivAt_expFrequency (j m : ℕ) (p : Polynomial ℂ) (w : ℂ) :
    HasDerivAt
      (fun z : ℂ => p.eval z * Complex.exp ((j : ℂ) * z))
      ((expFrequencyStep j m p).eval w * Complex.exp ((j : ℂ) * w)
        + (m : ℂ) * (p.eval w * Complex.exp ((j : ℂ) * w))) w := by
  have hp : HasDerivAt (fun z : ℂ => p.eval z) (p.derivative.eval w) w :=
    p.hasDerivAt w
  have he : HasDerivAt (fun z : ℂ => Complex.exp ((j : ℂ) * z))
      (Complex.exp ((j : ℂ) * w) * (j : ℂ)) w := by
    convert (Complex.hasDerivAt_exp ((j : ℂ) * w)).comp w
      (hasDerivAt_const_mul (j : ℂ)) using 1 <;> ring
  have hprod := hp.mul he
  convert hprod using 1 <;>
    simp [expFrequencyStep, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C] <;> ring

/-- The differential operator d/dw - m acts on the j-frequency term
by the polynomial coefficient transformation `expFrequencyStep`. -/
theorem deriv_expFrequency (j m : ℕ) (p : Polynomial ℂ) (w : ℂ) :
    deriv (fun z : ℂ => p.eval z * Complex.exp ((j : ℂ) * z)) w
      - (m : ℂ) * (p.eval w * Complex.exp ((j : ℂ) * w))
      = (expFrequencyStep j m p).eval w * Complex.exp ((j : ℂ) * w) := by
  have h := (hasDerivAt_expFrequency j m p w).deriv
  rw [h]
  ring

/-- The finite exponential-polynomial sum is differentiable, with derivative
obtained by differentiating each frequency term. -/
theorem deriv_expPolynomial_sum (S : Finset ℕ)
    (p : ℕ → Polynomial ℂ) (w : ℂ) :
    deriv (fun z : ℂ =>
      ∑ j ∈ S, (p j).eval z * Complex.exp ((j : ℂ) * z)) w =
      ∑ j ∈ S,
        ((p j).derivative.eval w + (j : ℂ) * (p j).eval w) *
          Complex.exp ((j : ℂ) * w) := by
  have hsum := HasDerivAt.fun_sum
    (u := S) (fun j hj => hasDerivAt_expFrequency j 0 (p j) w)
  simpa [expFrequencyStep] using hsum.deriv

/-- The operator d/dw-m acts termwise on a finite exponential polynomial.
This is the finite-sum bridge needed for support elimination. -/
theorem deriv_sub_frequency_expPolynomial_sum (S : Finset ℕ)
    (p : ℕ → Polynomial ℂ) (m : ℕ) (w : ℂ) :
    deriv (fun z : ℂ =>
      ∑ j ∈ S, (p j).eval z * Complex.exp ((j : ℂ) * z)) w
      - (m : ℂ) *
        (∑ j ∈ S, (p j).eval w * Complex.exp ((j : ℂ) * w)) =
      ∑ j ∈ S,
        (expFrequencyStep j m (p j)).eval w *
          Complex.exp ((j : ℂ) * w) := by
  rw [deriv_expPolynomial_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  simp [expFrequencyStep, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]
  ring

/-- The finite exponential-polynomial associated to a coefficient family
and finite frequency support. -/
def expPolynomial (S : Finset ℕ) (p : ℕ → Polynomial ℂ) : ℂ → ℂ :=
  fun w => ∑ j ∈ S, (p j).eval w * Complex.exp ((j : ℂ) * w)

/-- The differential operator d/dw-m on complex-valued functions. -/
def expEliminationOperator (m : ℕ) (g : ℂ → ℂ) : ℂ → ℂ :=
  fun w => deriv g w - (m : ℂ) * g w

/-- One application of the differential operator corresponds exactly to
one coefficient transformation on every frequency in the finite support. -/
theorem expEliminationOperator_expPolynomial (S : Finset ℕ)
    (p : ℕ → Polynomial ℂ) (m : ℕ) :
    expEliminationOperator m (expPolynomial S p) =
      expPolynomial S (fun j => expFrequencyStep j m (p j)) := by
  funext w
  exact deriv_sub_frequency_expPolynomial_sum S p m w

/-- Iterating the analytic elimination operator corresponds to iterating
the coefficient transformation, with the same finite support. -/
theorem iterate_expEliminationOperator_expPolynomial
    (S : Finset ℕ) (p : ℕ → Polynomial ℂ) (m r : ℕ) :
    (expEliminationOperator m)^[r] (expPolynomial S p) =
      expPolynomial S ((fun q j => expFrequencyStep j m (q j))^[r] p) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', ih,
        expEliminationOperator_expPolynomial]

/-- At the top frequency, iterated coefficient elimination is iterated
ordinary polynomial differentiation. -/
theorem iterate_top_frequency (m r : ℕ) (p : Polynomial ℂ) :
    ((fun q : Polynomial ℂ => expFrequencyStep m m q)^[r]) p =
      (Polynomial.derivative^[r]) p := by
  induction r with
  | zero => rfl
  | succ r ih =>
      rw [Function.iterate_succ_apply', expFrequencyStep_top, ih]

/-- At every lower frequency, iterated coefficient elimination preserves
nonzeroness. -/
theorem iterate_lower_frequency_ne_zero
    {j m : ℕ} (hjm : j < m) (r : ℕ)
    {p : Polynomial ℂ} (hp : p ≠ 0) :
    ((fun q : Polynomial ℂ => expFrequencyStep j m q)^[r]) p ≠ 0 := by
  induction r with
  | zero => simpa using hp
  | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact expFrequencyStep_ne_zero hjm ih

/-- Iterating a pointwise coefficient transformation acts independently
on each frequency coordinate. -/
theorem iterate_family_apply (G : Polynomial ℂ → Polynomial ℂ)
    (p : ℕ → Polynomial ℂ) (j r : ℕ) :
    ((fun q : ℕ → Polynomial ℂ => fun i => G (q i))^[r] p) j =
      (G^[r]) (p j) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      simp only [Function.iterate_succ_apply', Function.comp_apply]
      exact congrArg G ih

/-- After enough applications of d/dw-m, the maximal frequency disappears
while every smaller frequency in the original support remains nonzero. -/
theorem expPolynomial_support_reduction
    (S : Finset ℕ) (hS : S.Nonempty)
    (p : ℕ → Polynomial ℂ) (hp : ∀ j ∈ S, p j ≠ 0) :
    let m := S.max' hS
    let r := (p m).natDegree + 1
    let q := (fun q : ℕ → Polynomial ℂ =>
      (fun j => expFrequencyStep j m (q j))^[r]) p
    q m = 0 ∧
      (∀ j ∈ S.erase m, q j ≠ 0) ∧
      (∀ w : ℂ, expPolynomial S q w = expPolynomial (S.erase m) q w) := by
  classical
  dsimp
  let m := S.max' hS
  let r := (p m).natDegree + 1
  let G := fun q : Polynomial ℂ => expFrequencyStep m m q
  let F := fun q : ℕ → Polynomial ℂ => fun j => expFrequencyStep j m (q j)
  let q := F^[r] p
  have hm : m ∈ S := Finset.max'_mem S hS
  have htop : q m = 0 := by
    dsimp [q, F, G]
    rw [iterate_family_apply]
    rw [iterate_top_frequency]
    exact iterate_derivative_kills (p m)
  have hlow : ∀ j ∈ S.erase m, q j ≠ 0 := by
    intro j hj
    have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
    have hjne : j ≠ m := (Finset.mem_erase.mp hj).1
    have hjlt : j < m := lt_of_le_of_ne (Finset.le_max' j hjS) hjne
    dsimp [q, F]
    exact iterate_lower_frequency_ne_zero hjlt r (hp j hjS)
  have hsum : ∀ w : ℂ, expPolynomial S q w = expPolynomial (S.erase m) q w := by
    intro w
    unfold expPolynomial
    rw [← Finset.sum_erase_add S _ hm]
    simp [htop]
  exact ⟨htop, hlow, hsum⟩

/-- If an exponential polynomial vanishes identically, then every iterate
of the elimination operator also vanishes identically. -/
theorem iterate_expEliminationOperator_eq_zero
    (S : Finset ℕ) (p : ℕ → Polynomial ℂ) (m r : ℕ)
    (hzero : ∀ w : ℂ, expPolynomial S p w = 0) :
    ∀ w : ℂ,
      ((expEliminationOperator m)^[r] (expPolynomial S p)) w = 0 := by
  have hfun : expPolynomial S p = 0 := funext hzero
  rw [hfun]
  simp

/-- The support-reduction lemma transfers an identically zero relation
to an identically zero relation on the erased support. -/
theorem expPolynomial_relation_erases_max
    (S : Finset ℕ) (hS : S.Nonempty)
    (p : ℕ → Polynomial ℂ) (hp : ∀ j ∈ S, p j ≠ 0)
    (hzero : ∀ w : ℂ, expPolynomial S p w = 0) :
    let m := S.max' hS
    let r := (p m).natDegree + 1
    let q := (fun q : ℕ → Polynomial ℂ =>
      (fun j => expFrequencyStep j m (q j))^[r]) p
    ∀ w : ℂ, expPolynomial (S.erase m) q w = 0 := by
  classical
  dsimp
  let m := S.max' hS
  let r := (p m).natDegree + 1
  let F := fun q : ℕ → Polynomial ℂ =>
    fun j => expFrequencyStep j m (q j)
  let q := F^[r] p
  have hiter := iterate_expEliminationOperator_eq_zero S p m r hzero
  have hcorr := iterate_expEliminationOperator_expPolynomial S p m r
  have hq : ∀ w : ℂ, expPolynomial S q w = 0 := by
    intro w
    have := hiter w
    rw [hcorr] at this
    exact this
  obtain ⟨_, _, herase⟩ := expPolynomial_support_reduction S hS p hp
  intro w
  rw [← herase w]
  exact hq w

/-- A nonzero polynomial cannot vanish at every complex number. -/
theorem polynomial_ne_zero_has_nonzero_eval
    {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∃ w : ℂ, p.eval w ≠ 0 := by
  exact Polynomial.exists_eval_ne_zero_of_natDegree_lt_card p hp
    (by simp)

/-- Singleton-support exponential polynomials are nonzero: the exponential
factor never vanishes and the polynomial has a nonzero evaluation. -/
theorem expPolynomial_singleton_ne_zero
    (m : ℕ) {p : Polynomial ℂ} (hp : p ≠ 0) :
    ¬ ∀ w : ℂ, expPolynomial {m} (fun _ => p) w = 0 := by
  intro h
  obtain ⟨w, hw⟩ := polynomial_ne_zero_has_nonzero_eval hp
  have hz := h w
  simp only [expPolynomial, Finset.sum_singleton] at hz
  have he : Complex.exp ((m : ℂ) * w) ≠ 0 := Complex.exp_ne_zero _
  exact hw (mul_eq_zero.mp hz |>.resolve_right he)

/-- Finite-support exponential-polynomial independence, proved by strong
induction on support cardinality using the maximal-frequency elimination.
This is the central PP-B1 algebraic theorem. -/
theorem expPolynomial_independence_proved : ExpPolynomialIndependence := by
  classical
  intro S
  induction S using Finset.strongInductionOn with
  | h S ih =>
      intro p hp hS hzero
      by_cases hcard : S.card = 1
      · obtain ⟨m, hm⟩ := Finset.card_eq_one.mp hcard
        subst S
        apply expPolynomial_singleton_ne_zero m (hp m (by simp))
        intro w
        simpa [expPolynomial] using hzero w
      · have hcard2 : 1 < S.card := by
          have hpos : 0 < S.card := Finset.card_pos.mpr hS
          omega
        obtain ⟨m, hm⟩ := S.max'_exists hS
        have hred := expPolynomial_relation_erases_max S hS p hp hzero
        let T := S.erase m
        let q : ℕ → Polynomial ℂ :=
          (fun q j => expFrequencyStep j m (q j))^[(p m).natDegree + 1] p
        have hTne : T.Nonempty := by
          by_contra ht
          have hT : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
          have : S.card = 1 := by
            have hmS : m ∈ S := Finset.max'_mem S hS
            have hEq : S = {m} := by
              ext j
              simp only [Finset.mem_singleton]
              by_cases hj : j = m
              · simp [hj, hmS]
              · have : j ∈ S.erase m := Finset.mem_erase.mpr ⟨hj, by
                  have hle := Finset.le_max' j
                    (show j ∈ S from (Finset.mem_erase.mp (by simpa [T] using hj)).2)

                  exact hle⟩
                simpa [T, hT] using this
            simp [hEq]
          omega
        have hTcard : T.card < S.card := by
          simp [T, Finset.card_erase_of_mem (Finset.max'_mem S hS)]
        have hTcoeff : ∀ j ∈ T, q j ≠ 0 := by
          intro j hj
          have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
          have hjlt : j < m := lt_of_le_of_ne
            (Finset.le_max' j hjS) (Ne.symm (Finset.mem_erase.mp hj).1)
          exact iterate_lower_frequency_ne_zero hjlt
            ((p m).natDegree + 1) (hp j hjS)
        have hTzero : ∀ w : ℂ, expPolynomial T q w = 0 := by
          intro w
          have h := hred w
          simpa [T, q, expPolynomial] using h
        exact ih T hTcard q hTcoeff hTne hTzero

end NumberTheory.FrontdoorSpecialisation2.PairwisePartialSchanuel
