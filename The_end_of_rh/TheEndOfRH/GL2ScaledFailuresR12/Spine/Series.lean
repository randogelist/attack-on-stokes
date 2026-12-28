import TheEndOfRH.GL2ScaledFailuresR12.Spine.Zeros
import TheEndOfRH.GL2ScaledFailuresR12.Spine.Powers

/-! I indexes nonzero ideals, M prime moduli, X characters before
squaring and Y a group containing the finite residue characters.
The fixed omissions are encoded in the coefficients. -/

set_option autoImplicit false
noncomputable section
namespace R07GL2.Scaled.R12

open Filter
open scoped Classical Topology

structure EulerData (I M X Y : Type*) [Monoid X] [Group Y] where
  idealNorm : I → ℕ
  idealNorm_pos : ∀ n, 0 < idealNorm n
  finiteIdeals : ∀ N : ℕ, {n | idealNorm n ≤ N}.Finite
  coeff : I → ℂ
  primeTo : M → I → Prop
  eval : M → I → X →* ℂ
  residue : M → X →* Y
  finiteResidue : ∀ l x, IsOfFinOrder ((residue l x)^2)
  modNorm : M → ℕ
  allowed : M → Prop
  family : M → X → Prop
  freq : X → ℝ
  radius : ℝ
  radius_ge : 1 ≤ radius
  finiteCap : ∀ l, {x | family l x ∧ freq x ≤ radius}.Finite

variable {I M X Y : Type*} [Monoid X] [Group Y]

namespace EulerData

def star (E : EulerData I M X Y) (l : M) (x : X) : Prop :=
  (E.residue l x)^2 ≠ 1

def twistedCoeff (E : EulerData I M X Y) (l : M) (x : X) (n : I) : ℂ :=
  if E.primeTo l n then E.coeff n * (E.eval l n x)^2 else 0

def dirichletTerm (E : EulerData I M X Y) (l : M) (x : X) (s : ℂ) (n : I) : ℂ :=
  E.twistedCoeff l x n * (E.idealNorm n : ℂ) ^ (-s)

/-- The input identifies the analytic continuation on the half-plane
of convergence. Only ramified squares need an entire function. -/
structure Continuation (E : EulerData I M X Y) where
  twist : ∀ l x, E.star l x → EntireTwist
  series : ∀ l x (hx : E.star l x) (s : ℂ), 1 < s.re →
    HasSum (E.dirichletTerm l x s) ((twist l x hx).value s)

def analyticTwist (E : EulerData I M X Y) (A : E.Continuation) (l : M) (x : X) :
    EntireTwist :=
  if h : E.star l x then A.twist l x h else EntireTwist.unitTwist

theorem analyticTwist_eq (E : EulerData I M X Y) (A : E.Continuation)
    (l : M) (x : X) (h : E.star l x) :
    E.analyticTwist A l x = A.twist l x h := by
  simp [analyticTwist, h]

theorem series_eq (E : EulerData I M X Y) (A : E.Continuation)
    (l : M) (x : X) (h : E.star l x) (s : ℂ) (hs : 1 < s.re) :
    HasSum (E.dirichletTerm l x s) ((E.analyticTwist A l x).value s) := by
  rw [E.analyticTwist_eq A l x h]
  exact A.series l x h s hs

/-- The same coefficients determine the continuation everywhere. -/
theorem continuation_unique (E : EulerData I M X Y) (A B : E.Continuation)
    (l : M) (x : X) :
    (E.analyticTwist A l x).value = (E.analyticTwist B l x).value := by
  by_cases h : E.star l x
  · apply (E.analyticTwist A l x).analytic.eq_of_eventuallyEq
      (E.analyticTwist B l x).analytic (z₀ := (2 : ℂ))
    have ho : IsOpen {s : ℂ | (1 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hr : ∀ᶠ s : ℂ in 𝓝 (2 : ℂ), 1 < s.re :=
      ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by norm_num)
    filter_upwards [hr] with s hs
    exact (E.series_eq A l x h s hs).unique (E.series_eq B l x h s hs)
  · simp [analyticTwist, h]

/-- Analytic continuation is a property of the supplied series. -/
theorem continuation_eq (E : EulerData I M X Y) (A B : E.Continuation) : A = B := by
  have he : A.twist = B.twist := by
    funext l x hx
    apply EntireTwist.ext_value
    have hu := E.continuation_unique A B l x
    rw [E.analyticTwist_eq A l x hx, E.analyticTwist_eq B l x hx] at hu
    exact hu
  cases A with
  | mk f _ =>
    cases B with
    | mk g _ =>
      change f = g at he
      subst g
      rfl

/-- Gaussian in §86 with the exact upper cutoff and no unit ideal. -/
def smooth (U : ℝ) (N : ℕ) : ℝ :=
  Real.exp (-(9333155 / 10000000 : ℝ) * Real.log (N : ℝ) -
    (Real.log (N : ℝ) - Real.log U)^2 / (8 * Real.log U))

def shortRange (E : EulerData I M X Y) (U : ℝ) : Finset I :=
  (E.finiteIdeals ⌊U^20⌋₊).toFinset.filter (fun n => 1 < E.idealNorm n)

@[simp] theorem mem_shortRange (E : EulerData I M X Y) (U : ℝ) (n : I) :
    n ∈ E.shortRange U ↔ E.idealNorm n ≤ ⌊U^20⌋₊ ∧ 1 < E.idealNorm n := by
  simp [shortRange]

def polynomial (E : EulerData I M X Y) (U : ℝ) (l : M) (x : X) : ℂ :=
  ∑ n ∈ E.shortRange U, E.twistedCoeff l x n * (smooth U (E.idealNorm n) : ℂ)

/-- Evaluate the actual Gaussian sum, analytic support and vanishing order. -/
def data (E : EulerData I M X Y) (A : E.Continuation) : Twists M X where
  norm := E.modNorm
  allowed := E.allowed
  cap := fun l => (E.finiteCap l).toFinset
  freq := E.freq
  orderSq := fun l x => orderOf ((E.residue l x)^2)
  zeros := fun l x => (E.analyticTwist A l x).support
  mult := fun l x => analyticOrderNatAt (E.analyticTwist A l x).value
  magnitude := fun U l x => ‖E.polynomial U l x‖

@[simp] theorem mem_cap (E : EulerData I M X Y) (A : E.Continuation) (l : M) (x : X) :
    x ∈ (E.data A).cap l ↔ E.family l x ∧ E.freq x ≤ E.radius := by
  simp [data]

theorem power_value (E : EulerData I M X Y) (A : E.Continuation) (l : M)
    (U : ℝ) (x : X) (j : ℕ) :
    powerValue (E.data A) l U x j =
      ‖∑ n ∈ E.shortRange U,
        (if E.primeTo l n then E.coeff n * (E.eval l n x)^(2*j) else 0) *
          (smooth U (E.idealNorm n) : ℂ)‖ := by
  change ‖E.polynomial U l (x^j)‖ = _
  unfold polynomial
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  unfold twistedCoeff
  rw [map_pow, ← pow_mul, Nat.mul_comm j 2]

theorem star_of_power_lt (E : EulerData I M X Y) (A : E.Continuation)
    (l : M) (x : X) {j : ℕ} (hj : 0 < j) (hlt : j < (E.data A).orderSq l x) :
    E.star l (x^j) := by
  unfold star
  rw [map_pow, ← pow_mul, Nat.mul_comm j 2, pow_mul]
  change j < orderOf ((E.residue l x)^2) at hlt
  exact pow_ne_one_of_lt_orderOf hj.ne' hlt

theorem rect_iff (E : EulerData I M X Y) (A : E.Continuation)
    (l : M) (x : X) (h : E.star l x) {β v : ℝ} (hb : 0 ≤ β) (z : ℂ) :
    z ∈ (E.data A).rect l x β v ↔ (A.twist l x h).value z = 0 ∧
      β ≤ z.re ∧ |z.im - v| ≤ 2 := by
  change z ∈ ((E.analyticTwist A l x).support v).filter
    (fun w => β ≤ w.re ∧ |w.im - v| ≤ 2) ↔ _
  rw [E.analyticTwist_eq A l x h]
  exact (A.twist l x h).covers hb z

theorem distinct_le_counted (E : EulerData I M X Y) (A : E.Continuation)
    (l : M) (x : X) :
    (E.data A).distinctHigh l x 0 ≤ (E.data A).counted l x := by
  apply Twists.distinctHigh_le_counted
  intro z hz
  have hm : z ∈ (E.analyticTwist A l x).support 0 := (Finset.mem_filter.mp hz).1
  exact (E.analyticTwist A l x).multiplicity_pos
    (((E.analyticTwist A l x).mem_support 0 z).mp hm).2

/-- No nonstarred entry and no repeated squared residue character can
occur in this progression once the strict order bound holds. -/
theorem valid_powers (E : EulerData I M X Y) (A : E.Continuation)
    (l : M) (x : X) {J : ℕ} (hj : J < (E.data A).orderSq l x) :
    (∀ j ∈ powers J, E.star l (x^j)) ∧
      ∀ j ∈ powers J, ∀ k ∈ powers J,
        (E.residue l (x^j))^2 = (E.residue l (x^k))^2 → j = k := by
  have hb (j : ℕ) (h : j ∈ powers J) :
      0 < j ∧ j < orderOf ((E.residue l x)^2) := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp h
    exact ⟨hl, hu.trans_lt hj⟩
  constructor
  · intro j h
    exact E.star_of_power_lt A l x (hb j h).1 (hb j h).2
  · intro j h k h' he
    have hpow (i : ℕ) : (E.residue l (x^i))^2 = ((E.residue l x)^2)^i := by
      rw [map_pow, ← pow_mul, Nat.mul_comm i 2, pow_mul]
    rw [hpow j, hpow k] at he
    exact pow_injOn_Iio_orderOf (x := (E.residue l x)^2)
      (show j ∈ Set.Iio (orderOf ((E.residue l x)^2)) from (hb j h).2)
      (show k ∈ Set.Iio (orderOf ((E.residue l x)^2)) from (hb k h').2) he

theorem generator_order (E : EulerData I M X Y) (A : E.Continuation)
    {l : M} {x : X} {R : ℝ} {J : ℕ} (hR : 2 * (J : ℝ) ≤ R)
    (hx : x ∈ (E.data A).generators l R) : J < (E.data A).orderSq l x := by
  have h := (Finset.mem_filter.mp hx).2
  apply (Nat.cast_lt (α := ℝ)).mp
  refine lt_of_le_of_lt ?_ h
  have hJ : 0 ≤ (J : ℝ) := Nat.cast_nonneg _
  linarith only [hR, hJ, Real.add_one_le_exp (99 / 100 * R)]

end EulerData
end R07GL2.Scaled.R12
end
