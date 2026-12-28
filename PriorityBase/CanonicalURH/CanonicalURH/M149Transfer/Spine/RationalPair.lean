import CanonicalURH.M149Transfer.Spine.Rounded
import CanonicalURH.M149Transfer.Spine.FiniteGrid
import CanonicalURH.M149Transfer.Spine.ArithmeticVector

/-! Exact rational pairs for the rounded arrays and the grid of (175).
The scalar action is by ℚ. Multiplication of two complex pairs is explicit. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace UniversalRHTransfer
namespace Rational176
open scoped ComplexConjugate

abbrev Pair := ℚ × ℚ

def times (a b : Pair) : Pair :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def bar (a : Pair) : Pair := (a.1,-a.2)

def power (a : Pair) : ℕ → Pair
  | 0 => (1,0)
  | n+1 => times (power a n) a

def point (k : ℕ) (p : ℤ × ℤ) : Pair :=
  (gridCoord176 k p.1,gridCoord176 k p.2)

def radius (k : ℕ) (p : ℤ × ℤ) : ℚ :=
  min |(point k p).1| (1/2 - |(point k p).1|)

variable {L : ℕ}

def column (L : ℕ) (a : Pair) : Gaussian176 L :=
  fun i => bar (power a i.val)

def evaluate (u : Gaussian176 L) (a : Pair) : Pair :=
  ∑ i, times (u i) (power a i.val)

theorem gauss_re (a : Pair) : (gauss a).re = (a.1 : ℝ) := by
  simp [gauss,Complex.mul_re]

theorem gauss_im (a : Pair) : (gauss a).im = (a.2 : ℝ) := by
  simp [gauss,Complex.mul_im]

theorem gauss_inj : Function.Injective gauss := by
  intro a b h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  rw [gauss_re,gauss_re] at hr
  rw [gauss_im,gauss_im] at hi
  exact Prod.ext (by exact_mod_cast hr) (by exact_mod_cast hi)

theorem gauss_zero : gauss 0 = 0 := by simp [gauss]

theorem gauss_add (a b : Pair) : gauss (a+b) = gauss a + gauss b := by
  change gauss (a.1+b.1,a.2+b.2) = _
  simp only [gauss,Rat.cast_add]
  ring

theorem gauss_sub (a b : Pair) : gauss (a-b) = gauss a - gauss b := by
  change gauss (a.1-b.1,a.2-b.2) = _
  simp only [gauss,Rat.cast_sub]
  ring

theorem gauss_smul (r : ℚ) (a : Pair) : gauss (r • a) = (r : ℂ) * gauss a := by
  change gauss (r*a.1,r*a.2) = _
  simp only [gauss,Rat.cast_mul]
  ring

theorem gauss_times (a b : Pair) : gauss (times a b) = gauss a * gauss b := by
  apply Complex.ext
  · simp only [Complex.mul_re,gauss_re,gauss_im,times,Rat.cast_sub,Rat.cast_mul]
  · simp only [Complex.mul_im,gauss_re,gauss_im,times,Rat.cast_add,Rat.cast_mul]

theorem gauss_bar (a : Pair) : gauss (bar a) = conj (gauss a) := by
  apply Complex.ext
  · simp only [Complex.conj_re,gauss_re,bar]
  · simp only [Complex.conj_im,gauss_im,bar,Rat.cast_neg]

theorem gauss_power (a : Pair) (n : ℕ) : gauss (power a n) = gauss a ^ n := by
  induction n with
  | zero => simp [power,gauss]
  | succ n ih => rw [power,gauss_times,ih,pow_succ]

theorem gauss_sum {ι : Type*} (s : Finset ι) (f : ι → Pair) :
    gauss (∑ i ∈ s, f i) = ∑ i ∈ s, gauss (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,gauss_zero]
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, gauss_add, ih]

theorem gauss_point (k : ℕ) (p : ℤ × ℤ) :
    gauss (point k p) = gridPoint176 k p := by
  apply Complex.ext
  · exact gauss_re (point k p)
  · exact gauss_im (point k p)

theorem cast_radius (k : ℕ) (p : ℤ × ℤ) :
    (radius k p : ℝ) = margin (gridPoint176 k p) := by
  change ((min |gridCoord176 k p.1| (1/2 - |gridCoord176 k p.1|) : ℚ) : ℝ) =
    min |(gridCoord176 k p.1 : ℝ)| (1/2 - |(gridCoord176 k p.1 : ℝ)|)
  rw [Rat.cast_min]
  push_cast <;> rfl

theorem gaussian_apply (u : Gaussian176 L) (i : Fin (L+1)) :
    gaussian176 u i = gauss (u i) := rfl

theorem gaussian_inj : Function.Injective (@gaussian176 L) := by
  intro a b h
  funext i
  exact gauss_inj (congrFun h i)

theorem gaussian_add (a b : Gaussian176 L) :
    gaussian176 (a+b) = gaussian176 a + gaussian176 b := by
  funext i
  exact gauss_add (a i) (b i)

theorem gaussian_smul (r : ℚ) (a : Gaussian176 L) :
    gaussian176 (r • a) = (r : ℂ) • gaussian176 a := by
  funext i
  exact gauss_smul r (a i)

theorem gaussian_column (L : ℕ) (a : Pair) :
    gaussian176 (column L a) = column176 L (gauss a) := by
  funext i
  simp only [gaussian_apply, column, gauss_bar, gauss_power, column176]

theorem gauss_evaluate (u : Gaussian176 L) (a : Pair) :
    gauss (evaluate u a) = peval (gaussian176 u) (gauss a) := by
  simp only [evaluate,gauss_sum,gauss_times,gauss_power,peval,gaussian_apply]

end Rational176
end UniversalRHTransfer
