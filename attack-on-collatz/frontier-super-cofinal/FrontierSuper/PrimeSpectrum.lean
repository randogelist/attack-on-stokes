import FrontierSuper.Cofinal
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! Actual primitive Dirichlet characters and Mathlib L-functions.
The project-specific prime statistic is a parameter: the original AHVRPNT
implementation has not been linked. The required instance of its theorem,
the GRH/Hadamard transfer, and the Hurwitz identity are separate premises.
This prevents a receiving theorem from silently becoming a proof of an
unproved arithmetic estimate. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped BigOperators Topology
namespace FrontierSuper

structure PrimitiveDyadic where
  q : ℕ
  q_pos : 0 < q
  dyadic : ∃ k : ℕ, 2 ≤ k ∧ q = 2 ^ k
  char : DirichletCharacter ℂ q
  primitive : DirichletCharacter.IsPrimitive char
  nonprincipal : char ≠ 1

noncomputable def Lval (d : PrimitiveDyadic) (s : ℂ) : ℂ := by
  letI : NeZero d.q := ⟨ne_of_gt d.q_pos⟩
  exact DirichletCharacter.LFunction d.char s

noncomputable def completed (d : PrimitiveDyadic) : ℂ → ℂ := by
  letI : NeZero d.q := ⟨ne_of_gt d.q_pos⟩
  exact DirichletCharacter.completedLFunction d.char

noncomputable def charValue (d : PrimitiveDyadic) (n : ℕ) : ℂ :=
  d.char (n : ZMod d.q)

/-- Use real log of the positive base in every complex power. -/
noncomputable def posPower (n : ℕ) (s : ℂ) : ℂ :=
  Complex.exp ((Real.log (n : ℝ) : ℂ) * s)

noncomputable def transferMultiplier (s : ℂ) : ℂ :=
  (posPower 2 s - 1) / posPower 3 s - 1 / 3

noncomputable def scalarNormalization : ℝ :=
  (1 - posPower 2 (-sigmaStar)).re / (transferMultiplier sigmaStar).re

/-- Every label must be included exactly when its conductor divides a selected
cylinder modulus. Finset semantics prevents duplicates. -/
abbrev CharacterFamily := ℕ → ℕ → Finset PrimitiveDyadic

def FamilyComplete (family : CharacterFamily) : Prop :=
  ∀ X m : ℕ, ∀ d : PrimitiveDyadic,
    d ∈ family X m ↔ ∃ a : ℕ, a ∈ Representatives X m ∧ d.q ∣ cylinderModulus m a

noncomputable def coefficient (X m : ℕ) (d : PrimitiveDyadic) (s : ℂ) : ℂ := by
  classical
  exact transferMultiplier s * (1 - charValue d 3 * posPower 3 (-s)) /
    (1 - posPower 2 (-s)) *
    ∑ a ∈ (Representatives X m).filter (fun a => d.q ∣ cylinderModulus m a),
      star (charValue d a) / (Nat.totient (cylinderModulus m a) : ℂ)

noncomputable def compensatedSpectrum (family : CharacterFamily) (X m : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ family X m, coefficient X m d s * Lval d s

noncomputable def spectralKernel (s : ℂ) (t : ℝ) : ℂ :=
  Complex.log ((s - 1 / 2 - Complex.I * (t : ℂ)) /
    (3 / 2 - Complex.I * (t : ℂ))) - (s - 2) / (3 / 2 - Complex.I * (t : ℂ))

noncomputable def cutoff (H : ℕ) (t : ℝ) : ℝ :=
  max 0 (min 1 ((H : ℝ) + 1 - |t|))

noncomputable def cutoffKernel (H : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  (cutoff H t : ℂ) * spectralKernel s t

/-- Exact zero orders of the completed L-function, not an arbitrary supplied
sequence. A proof of summability on compact supports belongs to the
AHVRPNT/Hadamard interface, not to the arithmetic receiving theorem. -/
noncomputable def criticalLineStat (d : PrimitiveDyadic) (f : ℝ → ℂ) : ℂ :=
  ∑' t : ℝ, (analyticOrderNatAt (completed d) (1 / 2 + Complex.I * (t : ℂ)) : ℂ) * f t

/-- Gamma and Euler normalization based at 2; conductor exponential factors
cancel in this base-point-normalized formula. -/
noncomputable def normalization (d : PrimitiveDyadic) (s : ℂ) : ℂ :=
  completed d 2 / DirichletCharacter.gammaFactor d.char s *
    Complex.exp ((s - 2) * (deriv (completed d) 2 / completed d 2))

/-- Real corrected prime-power statistics supplied by the actual project.
Only the real/imaginary compact-cutoff instances are required below. -/
abbrev PrimeStatistic := PrimitiveDyadic → ℕ → (ℝ → ℝ) → ℝ

noncomputable def complexPrime (P : PrimeStatistic) (d : PrimitiveDyadic)
    (Y : ℕ) (f : ℝ → ℂ) : ℂ :=
  (P d Y (fun t => (f t).re) : ℂ) + Complex.I * (P d Y (fun t => (f t).im) : ℂ)

noncomputable def J (family : CharacterFamily) (P : PrimeStatistic) : Spectrum :=
  fun X m H Y s => ∑ d ∈ family X m,
    coefficient X m d s * (normalization d s *
      Complex.exp (complexPrime P d Y (cutoffKernel H s)))

/-- The exact critical-line reconstruction instance that must be supplied by
AHVRPNT; no unconditional project theorem is asserted by defining this Prop. -/
def AHVRPNT_CUTOFF (P : PrimeStatistic) : Prop :=
  ∀ d : PrimitiveDyadic, ∀ H : ℕ,
    Tendsto (fun Y : ℕ => complexPrime P d Y (cutoffKernel H sigmaStar)) atTop
      (𝓝 (criticalLineStat d (cutoffKernel H sigmaStar)))

/-- GRH for precisely the primitive dyadic completed functions used here. -/
def DYADIC_GRH : Prop :=
  ∀ d : PrimitiveDyadic, ∀ z : ℂ, completed d z = 0 → z.re = (1 / 2 : ℝ)

/-- Classical Hadamard reconstruction with zero-tail control. This analytical
bridge is an explicit outstanding Lean obligation. It is not replaced by an
assertion that AHVRPNT itself rules out off-line zeros. -/
def HADAMARD_FROM_DYADIC_GRH : Prop :=
  DYADIC_GRH → ∀ d : PrimitiveDyadic,
    Tendsto (fun H : ℕ => normalization d sigmaStar *
      Complex.exp (criticalLineStat d (cutoffKernel H sigmaStar))) atTop
      (𝓝 (Lval d sigmaStar))

private theorem finite_sum_limit {ι : Type*} (S : Finset ι)
    (f : ι → ℕ → ℂ) (g : ι → ℂ)
    (h : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n : ℕ => ∑ i ∈ S, f i n) atTop (𝓝 (∑ i ∈ S, g i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
  | @insert a S ha ih =>
    have h_a : Tendsto (f a) atTop (𝓝 (g a)) := h a (Finset.mem_insert_self _ _)
    have h_S := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h_a.add h_S

noncomputable def zeroSum (family : CharacterFamily) (X m H : ℕ) : ℂ :=
  ∑ d ∈ family X m, coefficient X m d sigmaStar *
    (normalization d sigmaStar * Complex.exp (criticalLineStat d (cutoffKernel H sigmaStar)))

theorem AHVRPNT_FINITE_SCALAR_RECONSTRUCTION
    (family : CharacterFamily) (P : PrimeStatistic)
    (hA : AHVRPNT_CUTOFF P) (hG : DYADIC_GRH)
    (hH : HADAMARD_FROM_DYADIC_GRH) (X m : ℕ) :
    IteratedLimitAt (fun H Y => J family P X m H Y sigmaStar)
      (compensatedSpectrum family X m sigmaStar) := by
  refine ⟨zeroSum family X m, ?_, ?_⟩
  · intro H
    unfold J zeroSum
    apply finite_sum_limit
    intro d _hd
    have hexp : ContinuousAt Complex.exp (criticalLineStat d (cutoffKernel H sigmaStar)) :=
      Complex.continuous_exp.continuousAt
    have ht : Tendsto (fun Y : ℕ => Complex.exp (complexPrime P d Y (cutoffKernel H sigmaStar)))
        atTop (𝓝 (Complex.exp (criticalLineStat d (cutoffKernel H sigmaStar)))) :=
      hexp.tendsto.comp (hA d H)
    exact tendsto_const_nhds.mul (tendsto_const_nhds.mul ht)
  · unfold zeroSum compensatedSpectrum
    apply finite_sum_limit
    intro d _hd
    exact tendsto_const_nhds.mul (hH hG d)

/-- Uniform scalar residual estimate from the exact primitive character
expansion and the Hurwitz tail. We record the weaker O(X 2^{-m}) error,
which follows on paper from the saved O(X 2^{-8m/5}) estimate. This is a
separate premise until the Hurwitz bridge is formalized. -/
def HURWITZ_SCALAR_TRANSFER (family : CharacterFamily) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ X m : ℕ, 1 ≤ X → X ≤ m →
    |scalarNormalization * (compensatedSpectrum family X m sigmaStar).re - Q Saturated X m|
      ≤ K * (X : ℝ) / (2 : ℝ) ^ m

private theorem nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 0 < (2 : ℕ) ^ m := pow_pos (by decide) _
    rw [pow_succ]
    omega

theorem hurwitz_to_scalar_transfer (family : CharacterFamily)
    (h : HURWITZ_SCALAR_TRANSFER family) :
    ScalarTransfer Saturated (fun X m => compensatedSpectrum family X m sigmaStar)
      scalarNormalization := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, hK, ?_⟩
  intro X m hX hm
  have hpow : 0 < (2 : ℝ) ^ m := pow_pos (by norm_num) _
  have hsmall : (X : ℝ) ≤ (2 : ℝ) ^ m := by
    exact_mod_cast (hm.trans (nat_le_two_pow m))
  exact (h X m hX hm).trans ((div_le_iff₀ hpow).2 (mul_le_mul_of_nonneg_left hsmall hK))

/-- The complete conditional receiving theorem. No hypothesis is discharged by
its name; no global research axiom is declared. The arithmetic frontier and
its equivalent scalar condition remain open. -/
theorem FRONTIER_SUPER_COFINAL_IMPLIES_SHORTCUT_COLLATZ
    (family : CharacterFamily) (P : PrimeStatistic)
    (_hFamily : FamilyComplete family)
    (hBad : BadRenewalPrefixWitness) (hGood : GoodRenewalPrefixCutoff)
    (hAmp : InverseBasinAmplification)
    (hA : AHVRPNT_CUTOFF P) (hG : DYADIC_GRH)
    (hH : HADAMARD_FROM_DYADIC_GRH) (hHur : HURWITZ_SCALAR_TRANSFER family)
    (hFrontier : FRONTIER_SUPER_COFINAL (J family P)) : ShortcutCollatz := by
  apply cofinal_mass_implies_shortcut_collatz (renewal_stabilizes hBad hGood) hAmp
  exact cofinal_spectrum_to_mass (J family P) Saturated
    (fun X m => compensatedSpectrum family X m sigmaStar) scalarNormalization
    (AHVRPNT_FINITE_SCALAR_RECONSTRUCTION family P hA hG hH)
    (hurwitz_to_scalar_transfer family hHur) hFrontier

theorem FRONTIER_SUPER_COFINAL_IMPLIES_COLLATZ
    (family : CharacterFamily) (P : PrimeStatistic)
    (hFamily : FamilyComplete family)
    (hBad : BadRenewalPrefixWitness) (hGood : GoodRenewalPrefixCutoff)
    (hAmp : InverseBasinAmplification)
    (hA : AHVRPNT_CUTOFF P) (hG : DYADIC_GRH)
    (hH : HADAMARD_FROM_DYADIC_GRH) (hHur : HURWITZ_SCALAR_TRANSFER family)
    (hFrontier : FRONTIER_SUPER_COFINAL (J family P)) : Collatz :=
  shortcut_implies_collatz (FRONTIER_SUPER_COFINAL_IMPLIES_SHORTCUT_COLLATZ
    family P hFamily hBad hGood hAmp hA hG hH hHur hFrontier)

/-- Reverse implication requires neither AHVRPNT nor a spectral convergence
rate: with independent cutoffs, every fixed window can be emptied. -/
theorem FRONTIER_SUPER_COFINAL_OF_SHORTCUT_COLLATZ
    (family : CharacterFamily) (P : PrimeStatistic)
    (hFamily : FamilyComplete family) (hStable : Stabilizes Saturated)
    (hC : ShortcutCollatz) : FRONTIER_SUPER_COFINAL (J family P) := by
  classical
  apply tail_to_frontier
  refine ⟨0, le_rfl, ?_⟩
  intro X₀
  obtain ⟨M, hM⟩ := finite_stabilizes hStable X₀
  let m := max M X₀
  have hMm : M ≤ m := le_max_left _ _
  have hXm : X₀ ≤ m := le_max_right _ _
  have hEmpty : Representatives X₀ m = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro a ha
    have hf : a ∈ (Finset.range (X₀ + 1)).filter
        (fun a => OddPositive a ∧ Saturated m a) := by
      simpa only [Representatives] using ha
    have ha' := Finset.mem_filter.mp hf
    have hle : a ≤ X₀ := by have := Finset.mem_range.mp ha'.1; omega
    have hbad : Bad a := (hM m hMm a hle ha'.2.1).1 ha'.2.2
    exact hbad (hC a ha'.2.1.1)
  have hFamilyEmpty : family X₀ m = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.2
    intro d hd
    obtain ⟨a, ha, _⟩ := (hFamily X₀ m d).1 hd
    exact Finset.notMem_empty a (hEmpty ▸ ha)
  refine ⟨X₀, le_rfl, m, hXm, 0, ?_⟩
  intro H _
  refine ⟨0, ?_⟩
  intro Y _ s _
  simp [J, hFamilyEmpty]

theorem FRONTIER_SUPER_COFINAL_IFF_SHORTCUT_COLLATZ
    (family : CharacterFamily) (P : PrimeStatistic)
    (hFamily : FamilyComplete family)
    (hBad : BadRenewalPrefixWitness) (hGood : GoodRenewalPrefixCutoff)
    (hAmp : InverseBasinAmplification)
    (hA : AHVRPNT_CUTOFF P) (hG : DYADIC_GRH)
    (hH : HADAMARD_FROM_DYADIC_GRH) (hHur : HURWITZ_SCALAR_TRANSFER family) :
    FRONTIER_SUPER_COFINAL (J family P) ↔ ShortcutCollatz :=
  ⟨FRONTIER_SUPER_COFINAL_IMPLIES_SHORTCUT_COLLATZ family P hFamily hBad hGood hAmp hA hG hH hHur,
    FRONTIER_SUPER_COFINAL_OF_SHORTCUT_COLLATZ family P hFamily (renewal_stabilizes hBad hGood)⟩

/-- The selected single conditional rule. Every field is an explicit proof
obligation; in particular this is NOT an inhabitant of the rule. -/
structure FRONTIER_SUPER_RULE (family : CharacterFamily) (P : PrimeStatistic) : Prop where
  complete : FamilyComplete family
  renewalBad : BadRenewalPrefixWitness
  renewalGood : GoodRenewalPrefixCutoff
  inverseBasin : InverseBasinAmplification
  ahvrpnt : AHVRPNT_CUTOFF P
  dyadicGRH : DYADIC_GRH
  hadamard : HADAMARD_FROM_DYADIC_GRH
  hurwitz : HURWITZ_SCALAR_TRANSFER family
  frontier : FRONTIER_SUPER_COFINAL (J family P)

/-- The named root receiving endpoint. This theorem's conclusion is ordinary
positive-integer Collatz, and its premise is deliberately not suppressed. -/
theorem COLLATZ_FROM_FRONTIER_SUPER_RULE
    (family : CharacterFamily) (P : PrimeStatistic)
    (h : FRONTIER_SUPER_RULE family P) : Collatz :=
  FRONTIER_SUPER_COFINAL_IMPLIES_COLLATZ family P h.complete h.renewalBad
    h.renewalGood h.inverseBasin h.ahvrpnt h.dyadicGRH h.hadamard h.hurwitz h.frontier

end FrontierSuper
