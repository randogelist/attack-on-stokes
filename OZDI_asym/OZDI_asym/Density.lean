import OZDI_asym.main
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Density and algebraic independence on infinite sets of shifts

All coordinates are translated together. The polynomial is fixed before
taking the limit. The algebraic independence below is in an algebra of
sequences modulo finite exceptions on a specified infinite set.
-/

noncomputable section

namespace Secondgen.Admission.OZDIAsym

open Filter
open scoped Topology

/-- A fixed hypersurface is visited at only finitely many shifts. -/
theorem finite_zeros {P : Test} (hp : P ≠ 0) : {r : ℕ | value P r = 0}.Finite := by
  obtain ⟨B, hB⟩ := eventually_atTop.mp (eventual_nonzero hp)
  exact (Set.finite_lt_nat B).subset fun r hr => lt_of_not_ge fun h => hB r h hr

/-- Every infinite set of shifts detects every nonzero polynomial. -/
theorem eq_zero_of_vanishes_on_infinite {A : Set ℕ} (hA : A.Infinite)
    {P : Test} (h : ∀ r ∈ A, value P r = 0) : P = 0 := by
  by_contra hp
  exact hA ((finite_zeros hp).subset fun r hr => h r hr)

/-- The supremum over *all* window starts tends to zero, even when a
failure includes small values up to the margin (r+1)^(-2r). -/
theorem uniform_failure_density (S : Finset Test) :
    Tendsto (fun L : ℕ => ⨆ u : ℕ, (failures S u L : ℝ) / L) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := tail_and_windows S
  have bound (L u : ℕ) : (failures S u L : ℝ) / L ≤ (C : ℝ) / L :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr (hC u L)) (Nat.cast_nonneg L)
  refine squeeze_zero ?_ (fun L => ciSup_le (bound L))
    (tendsto_const_div_atTop_nhds_zero_nat (C : ℝ))
  intro L
  have hb : BddAbove (Set.range fun u : ℕ => (failures S u L : ℝ) / L) :=
    ⟨(C : ℝ) / L, by rintro _ ⟨u, rfl⟩; exact bound L u⟩
  refine le_trans ?_ (le_ciSup hb 0)
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Equality of these germs means equality outside a finite subset of A. -/
abbrev ShiftGerm (A : Set ℕ) := Germ (cofinite ⊓ principal A) ℂ

def toShiftGerm (A : Set ℕ) : (ℕ → ℂ) →+* ShiftGerm A :=
  Germ.coeRingHom (cofinite ⊓ principal A)

-- The scalar action is pointwise, as in the FDSP₂ realization of Dirichlet series.
scoped instance shiftGermAlgebra (A : Set ℕ) : Algebra ℂ (ShiftGerm A) :=
  Algebra.ofModule
    (fun c f g => Germ.inductionOn₂ f g fun u v =>
      congrArg (fun w : ℕ → ℂ => toShiftGerm A w) (smul_mul_assoc c u v))
    (fun c f g => Germ.inductionOn₂ f g fun u v =>
      congrArg (fun w : ℕ → ℂ => toShiftGerm A w) (mul_smul_comm c u v))

def jetGerm (A : Set ℕ) (i : Index) : ShiftGerm A :=
  toShiftGerm A (fun r => shiftedJet r i)

theorem aeval_jetGerm (A : Set ℕ) (P : Test) :
    MvPolynomial.aeval (jetGerm A) P = toShiftGerm A (value P) := by
  unfold value
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.aeval_C]
    rw [Algebra.algebraMap_eq_smul_one]
    change toShiftGerm A (c • (1 : ℕ → ℂ)) = _
    apply congrArg (toShiftGerm A)
    funext r
    simp
  | add P Q hp hq =>
    rw [map_add, hp, hq, ← map_add]
    exact congrArg (toShiftGerm A) (funext fun r => (map_add
      (MvPolynomial.aeval (shiftedJet r)) P Q).symm)
  | mul_X P i hp =>
    rw [map_mul, MvPolynomial.aeval_X, hp, jetGerm, ← map_mul]
    apply congrArg (toShiftGerm A)
    funext r
    rw [Pi.mul_apply, map_mul, MvPolynomial.aeval_X]

/-- All orders of all translated odd-zeta jets are jointly algebraically
independent over the complex constants modulo finite exceptions on A. -/
theorem independent_on_infinite {A : Set ℕ} (hA : A.Infinite) :
    AlgebraicIndependent ℂ (jetGerm A) := by
  have : (cofinite ⊓ principal A).NeBot := hA.cofinite_inf_principal_neBot
  apply algebraicIndependent_iff.mpr
  intro P he
  rw [aeval_jetGerm, ← map_zero (toShiftGerm A)] at he
  have hz : value P =ᶠ[cofinite ⊓ principal A] (0 : ℕ → ℂ) := Germ.coe_eq.mp he
  by_contra hp
  have hn : ∀ᶠ r in cofinite ⊓ principal A, value P r ≠ 0 :=
    (finite_zeros hp).eventually_cofinite_notMem.filter_mono inf_le_left
  obtain ⟨r, hr, hne⟩ := (hz.and hn).exists
  exact hne hr

end Secondgen.Admission.OZDIAsym

end
