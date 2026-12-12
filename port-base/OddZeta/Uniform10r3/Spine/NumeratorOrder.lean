import OddZeta.Uniform10r3.Spine.PoleOrder

/-! A class basis element of degree e multiplies the numerator by
((X−b)(X+b))^e. At a pole in the class ±b, one linear factor per degree
contributes a prime. Outer numerator factors are counted separately. -/
noncomputable section
namespace UniformOddZeta

def atPole (a : ℚ) : Polynomial ℚ →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.taylorAlgHom a).toRingHom

theorem atPole_X (a : ℚ) : atPole a Polynomial.X = PowerSeries.C a + PowerSeries.X := by
  change ((Polynomial.taylor a Polynomial.X : Polynomial ℚ) : PowerSeries ℚ) = _
  rw [Polynomial.taylor_X, Polynomial.coe_add, Polynomial.coe_C, Polynomial.coe_X, add_comm]

theorem atPole_C (a b : ℚ) : atPole a (Polynomial.C b) = PowerSeries.C b := by
  change ((Polynomial.taylor a (Polynomial.C b) : Polynomial ℚ) : PowerSeries ℚ) = _
  rw [Polynomial.taylor_C, Polynomial.coe_C]

def pairPoly (b : ℚ) : Polynomial ℚ :=
  (Polynomial.X - Polynomial.C b) * (Polynomial.X + Polynomial.C b)

theorem atPole_pair (a b : ℚ) :
    atPole a (pairPoly b) = (PowerSeries.C (a-b) + PowerSeries.X) *
      (PowerSeries.C (a+b) + PowerSeries.X) := by
  rw [pairPoly, map_mul, map_sub, map_add, atPole_X, atPole_C, map_sub, map_add]
  ring

def extracted (p : ℕ) (H : ℤ) (x : ℚ) : ℤ :=
  if x = 0 then H else min H (padicValRat p x)

def pairGain (p : ℕ) (H : ℤ) (a b : ℚ) : ℤ :=
  extracted p H (a-b) + extracted p H (a+b)

def outerGain (p t : ℕ) (H : ℤ) (a : ℚ) : ℤ :=
  ∑ j ∈ Finset.Ico (poleEnd t) (M t), pairGain p H a (↑(j+1:ℕ))

variable {p : ℕ} [Fact p.Prime]

theorem factor_order (H : ℤ) (x : ℚ) :
    SeriesOrder p H (extracted p H x) (PowerSeries.C x + PowerSeries.X) := by
  refine SeriesOrder.linear x ?_ ?_
  · unfold extracted
    split
    · exact le_rfl
    · exact min_le_left _ _
  · intro hx
    rw [extracted, if_neg hx]
    exact min_le_right _ _

theorem pair_order (H : ℤ) (a b : ℚ) :
    SeriesOrder p H (pairGain p H a b) (atPole a (pairPoly b)) := by
  rw [atPole_pair, pairGain]
  exact (factor_order H _).mul (factor_order H _)

theorem numerator_order (H : ℤ) (r t e : ℕ) (a : ℚ) :
    SeriesOrder p H ((↑(2*e+1:ℕ):ℤ)*extracted p H a + (r:ℤ)*outerGain p t H a)
      (atPole a (innerNumerator r t e)) := by
  change SeriesOrder p H _ (atPole a (Polynomial.X ^ (2*e+1) *
    (∏ j ∈ Finset.Ico (poleEnd t) (M t), pairPoly (↑(j+1:ℕ))) ^ r))
  rw [map_mul, map_pow, map_pow, map_prod, atPole_X]
  have ho : SeriesOrder p H (outerGain p t H a)
      (∏ j ∈ Finset.Ico (poleEnd t) (M t), atPole a (pairPoly (↑(j+1:ℕ)))) :=
    SeriesOrder.prod _ _ (fun j => pairGain p H a (↑(j+1:ℕ)))
      (fun j _ => pair_order H a _)
  exact ((factor_order H a).pow (2*e+1)).mul (ho.pow r)

def centeredSeries (r t e : ℕ) (b : ℚ) (i : Fin (2*poleEnd t+1)) :=
  innerSeries r t 0 i * (atPole (innerPole t i) (pairPoly b))^e

theorem centered_series_order (H : ℤ) (r t e : ℕ) (b : ℚ)
    (i : Fin (2*poleEnd t+1))
    (hH : ∀ j ∈ Finset.univ.erase i, padicValRat p (innerPole t i - innerPole t j) ≤ H) :
    SeriesOrder p H (extracted p H (innerPole t i) +
      (r:ℤ)*outerGain p t H (innerPole t i) - poleLoss p r t i +
        (e:ℤ)*pairGain p H (innerPole t i) b)
      (centeredSeries r t e b i) := by
  have hn := numerator_order (p := p) H r t 0 (innerPole t i)
  norm_num only [mul_zero, zero_add, Nat.cast_one, one_mul] at hn
  exact (inner_series_order r t 0 i H _ hH hn).mul
    ((pair_order H (innerPole t i) b).pow e)

#print axioms UniformOddZeta.centered_series_order
end UniformOddZeta
