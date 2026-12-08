import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# TRANS_59 — SOLOBOLO odd-zeta moment equivalence [UNCOMPILED]

A single, explicit, proposition-valued AX input for the odd-zeta scalar-product
realization. It is passed as a theorem argument; it is not installed with the
Lean global axiom command.

For each odd weight s = 2*k+3, the AX supplies a contractive self-adjoint
orbit whose Gram entries are the shifted Hurwitz-zeta moments
  ζ(s) - sum_{r=1}^{i+j} r^(-s).
No irrationality statement is contained in this input.
-/

noncomputable section
open scoped BigOperators

namespace ZetaOdd.SOLOBOLO

def oddWeight (k : ℕ) : ℕ := 2 * k + 3

def oddZetaValue (k : ℕ) : ℝ :=
  (riemannZeta ((oddWeight k : ℕ) : ℂ)).re

def oddHarmonic (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, 1 / ((j + 1 : ℝ) ^ oddWeight k)

def oddZetaMoment (k n : ℕ) : ℝ :=
  oddZetaValue k - oddHarmonic k n

@[simp] theorem oddHarmonic_zero (k : ℕ) :
    oddHarmonic k 0 = 0 := by
  simp [oddHarmonic]

@[simp] theorem oddZetaMoment_zero (k : ℕ) :
    oddZetaMoment k 0 = oddZetaValue k := by
  simp [oddZetaMoment]

/-- Real scalar-product geometry used by the SOLOBOLO receiver. -/
structure ScalarProductGeometry where
  Vec : Type
  inner : Vec → Vec → ℝ
  normSq : Vec → ℝ
  normSq_eq_inner_self : ∀ x, normSq x = inner x x
  inner_symmetric : ∀ x y, inner x y = inner y x
  normSq_nonnegative : ∀ x, 0 ≤ normSq x
  cauchy_sq : ∀ x y, inner x y ^ 2 ≤ normSq x * normSq y
  gram_form_nonnegative :
    ∀ (n : ℕ) (c : Fin n → ℝ) (v : Fin n → Vec),
      0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        c i * c j * inner (v i) (v j)

/--
One odd weight's SOLOBOLO model. step_selfAdjoint and step_contractive
record the symmetric contractive orbit underlying BKQR. gram_readout
identifies the complete Pearson/Hurwitz matrix.
-/
structure OddZetaMomentModel (k : ℕ) where
  geometry : ScalarProductGeometry
  u : geometry.Vec
  step : geometry.Vec → geometry.Vec
  orbit : ℕ → geometry.Vec
  orbit_zero : orbit 0 = u
  orbit_succ : ∀ n, orbit (n + 1) = step (orbit n)
  step_selfAdjoint : ∀ x y,
    geometry.inner (step x) y = geometry.inner x (step y)
  step_contractive : ∀ x,
    geometry.normSq (step x) ≤ geometry.normSq x
  gram_readout : ∀ i j,
    geometry.inner (orbit i) (orbit j) = oddZetaMoment k (i + j)

/--
The sole proposed odd-zeta SOLOBOLO AX input. It asserts the moment
equivalence/representation for every odd weight, but does not assert
irrationality, Pearson arithmetic, or determinant decay.
-/
def AX_SOLOBOLO_ODD_ZETA_EQUIVALENCE : Prop :=
  ∀ k : ℕ, Nonempty (OddZetaMomentModel k)

theorem pearson_entry_eq_inner
    {k : ℕ} (M : OddZetaMomentModel k) (i j : ℕ) :
    oddZetaValue k - oddHarmonic k (i + j) =
      M.geometry.inner (M.orbit i) (M.orbit j) := by
  rw [M.gram_readout]
  rfl

theorem pearson_gram_quadratic_nonnegative
    {k : ℕ} (M : OddZetaMomentModel k) (n : ℕ) (c : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      c i * c j * oddZetaMoment k (i.val + j.val) := by
  simpa only [M.gram_readout] using
    M.geometry.gram_form_nonnegative n c (fun i => M.orbit i.val)

theorem moment_readout
    {k : ℕ} (M : OddZetaMomentModel k) (n : ℕ) :
    M.geometry.inner M.u (M.orbit n) = oddZetaMoment k n := by
  simpa only [M.orbit_zero, Nat.zero_add] using M.gram_readout 0 n

theorem base_energy_eq_odd_zeta
    {k : ℕ} (M : OddZetaMomentModel k) :
    M.geometry.normSq M.u = oddZetaValue k := by
  rw [M.geometry.normSq_eq_inner_self, ← M.orbit_zero, M.gram_readout]
  simp [oddZetaMoment, oddHarmonic]

theorem orbit_energy_le_base
    {k : ℕ} (M : OddZetaMomentModel k) (n : ℕ) :
    M.geometry.normSq (M.orbit n) ≤ M.geometry.normSq M.u := by
  induction n with
  | zero =>
      simp [M.orbit_zero]
  | succ n ih =>
      rw [M.orbit_succ]
      exact le_trans (M.step_contractive (M.orbit n)) ih

def hopfDefect {k : ℕ} (M : OddZetaMomentModel k) (n : ℕ) : ℝ :=
  M.geometry.normSq M.u *
    (M.geometry.normSq M.u - M.geometry.normSq (M.orbit n))

def gramDefect {k : ℕ} (M : OddZetaMomentModel k) (n : ℕ) : ℝ :=
  M.geometry.normSq M.u * M.geometry.normSq (M.orbit n) -
    (M.geometry.inner M.u (M.orbit n)) ^ 2

theorem hopfDefect_nonnegative
    {k : ℕ} (M : OddZetaMomentModel k) (n : ℕ) :
    0 ≤ hopfDefect M n := by
  unfold hopfDefect
  exact mul_nonneg
    (M.geometry.normSq_nonnegative M.u)
    (sub_nonneg.mpr (orbit_energy_le_base M n))

theorem gramDefect_nonnegative
    {k : ℕ} (M : OddZetaMomentModel k) (n : ℕ) :
    0 ≤ gramDefect M n := by
  unfold gramDefect
  exact sub_nonneg.mpr (M.geometry.cauchy_sq M.u (M.orbit n))

theorem moment_defect_eq_two_channel_sum
    {k : ℕ} (M : OddZetaMomentModel k) (n : ℕ) :
    M.geometry.normSq M.u ^ 2 -
      (M.geometry.inner M.u (M.orbit n)) ^ 2 =
        hopfDefect M n + gramDefect M n := by
  unfold hopfDefect gramDefect
  ring

end ZetaOdd.SOLOBOLO
