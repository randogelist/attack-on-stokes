import EmporerAllDimensions.Spine.BX01
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Reality and periodicity for the mixed Fourier–sinc basis.

Negating the frequency changes the first lattice block only. The same
involution on the index pairs works for unordered sums in every dimension.
The synthesis results assume convergence explicitly. -/

set_option autoImplicit false

namespace EmporerAllDimensions.MixedReality
noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

variable {a b : ℕ}

theorem wave_reflect (k : Lattice (a + b)) (n : Lattice b) (x : Residual (a + b)) :
    BX01.wave (a := a) (b := b) (-k) n x =
      conj (BX01.wave (a := a) (b := b) k n x) := by
  have hint (j : Fin (a + b)) : conj (k j : ℂ) = (k j : ℂ) :=
    Complex.conj_ofReal (k j : ℝ)
  have hphase :
      (∑ j, 2 * (Real.pi : ℂ) * Complex.I * ((-k) j : ℂ) * (x j : ℂ)) =
      conj (∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * (x j : ℂ)) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.neg_apply, Int.cast_neg, map_mul, Complex.conj_ofNat,
      Complex.conj_I, Complex.conj_ofReal, hint]
    ring
  unfold BX01.wave
  rw [hphase, Complex.exp_conj, map_mul, Complex.conj_ofReal]

/-- Analysis on an arbitrary integration set. The symmetry of the Bochner
integral is independent of the integrability proof. -/
def analyzeOn (a b : ℕ) (s : Set (Residual (a + b)))
    (u : Residual (a + b) → Residual (a + b)) : Coeff a b :=
  fun i k n => ∫ x in s, (u x i : ℂ) * conj (BX01.wave (a := a) (b := b) k n x)

theorem analysis_hermitian (a b : ℕ) (s : Set (Residual (a + b)))
    (u : Residual (a + b) → Residual (a + b)) :
    Hermitian (a := a) (b := b) (analyzeOn a b s u) := by
  intro i k n
  unfold analyzeOn
  rw [← integral_conj]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [wave_reflect, map_mul, Complex.conj_ofReal]

/-- On the purely periodic face the identity coefficient is the mean. -/
theorem periodic_zero (a : ℕ) (s : Set (Residual a)) (u : Residual a → Residual a)
    (i : Fin a) : analyzeOn a 0 s u i 0 0 = ((∫ x in s, u x i) : ℂ) := by
  simp [analyzeOn, BX01.wave_periodic, integral_complex_ofReal]

/-- Translation by a unit period leaves the sinc argument unchanged. -/
theorem wave_shift (k : Lattice (a + b)) (n : Lattice b)
    (x : Residual (a + b)) (j : Fin a) :
    BX01.wave (a := a) (b := b) k n (x + Pi.single (Fin.castAdd b j) 1) =
      BX01.wave (a := a) (b := b) k n x := by
  let e : Residual (a + b) := Pi.single (Fin.castAdd b j) 1
  have htail : (fun r : Fin b => (x + e) (Fin.natAdd a r)) =
      (fun r : Fin b => x (Fin.natAdd a r)) := by
    funext r
    have hne : Fin.natAdd a r ≠ Fin.castAdd b j := by
      intro he
      have hv := congrArg Fin.val he
      change a + r.val = j.val at hv
      omega
    simp only [e, Pi.add_apply, Pi.single_eq_of_ne hne, add_zero]
  have hx (l : Fin (a + b)) :
      ((x + e) l : ℂ) = (x l : ℂ) + if l = Fin.castAdd b j then 1 else 0 := by
    by_cases h : l = Fin.castAdd b j <;> simp [e, h]
  have hphase :
      (∑ l, 2 * (Real.pi : ℂ) * Complex.I * (k l : ℂ) * ((x + e) l : ℂ)) =
      (∑ l, 2 * (Real.pi : ℂ) * Complex.I * (k l : ℂ) * (x l : ℂ)) +
        (k (Fin.castAdd b j) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    simp only [hx, mul_add, Finset.sum_add_distrib]
    simp [mul_ite] <;> ring
  change BX01.wave (a := a) (b := b) k n (x + e) = _
  unfold BX01.wave
  rw [htail, hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

def reflect (a b : ℕ) : PairIndex a b ≃ PairIndex a b where
  toFun p := (-p.1, p.2)
  invFun p := (-p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

def term (a b : ℕ) (A : Coeff a b) (x : Residual (a + b)) (i : Fin (a + b))
    (p : PairIndex a b) : ℂ :=
  A i p.1 p.2 * BX01.wave (a := a) (b := b) p.1 p.2 x

theorem hasSum_real {A : Coeff a b} (hA : Hermitian (a := a) (b := b) A)
    {x : Residual (a + b)} {i : Fin (a + b)} {z : ℂ}
    (hs : HasSum (term a b A x i) z) : (z.re : ℂ) = z := by
  apply Complex.conj_eq_iff_re.mp
  have hc : HasSum (fun p => conj (term a b A x i p)) (conj z) :=
    Complex.hasSum_conj'.mpr hs
  apply hc.unique
  apply ((reflect a b).hasSum_iff.mpr hs).congr_fun
  intro p
  change conj (term a b A x i p) = term a b A x i (-p.1, p.2)
  simp only [term, hA i p.1 p.2, wave_reflect, map_mul]

theorem represented_periodic {A : Coeff a b}
    {u : Residual (a + b) → Residual (a + b)}
    (hu : ∀ x i, HasSum (term a b A x i) (u x i : ℂ)) (x : Residual (a + b)) (j : Fin a) :
    u (x + Pi.single (Fin.castAdd b j) 1) = u x := by
  funext i
  apply Complex.ofReal_injective
  apply (hu (x + Pi.single (Fin.castAdd b j) 1) i).unique
  apply (hu x i).congr_fun
  intro p
  simp only [term, wave_shift]

/-- Once convergence is known, Hermitian arrays synthesize a real periodic
lift with the specified unordered sums. -/
theorem exists_real_periodic (A : Coeff a b) (hA : Hermitian (a := a) (b := b) A)
    (hs : ∀ x i, Summable (term a b A x i)) :
    ∃ u : Residual (a + b) → Residual (a + b),
      (∀ x i, HasSum (term a b A x i) (u x i : ℂ)) ∧
      (∀ x (j : Fin a), u (x + Pi.single (Fin.castAdd b j) 1) = u x) := by
  let u : Residual (a + b) → Residual (a + b) :=
    fun x i => (∑' p, term a b A x i p).re
  have hu : ∀ x i, HasSum (term a b A x i) (u x i : ℂ) := by
    intro x i
    have h := (hs x i).hasSum
    dsimp only [u]
    rw [hasSum_real hA h]
    exact h
  exact ⟨u, hu, represented_periodic (a := a) (b := b) (A := A) (u := u) hu⟩

end
end EmporerAllDimensions.MixedReality
