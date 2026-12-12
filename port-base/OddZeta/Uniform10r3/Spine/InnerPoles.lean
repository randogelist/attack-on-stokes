import OddZeta.Uniform10r3.Spine.Expansion

/-! Partial fractions restricted to the true pole interval. The local
Taylor coefficients are given explicitly for use in valuation bounds. -/
noncomputable section
namespace UniformOddZeta

/-- Numerator over the reduced denominator with multiplicity cutoff r - r
at every integer in the interval from -poleEnd t to poleEnd t. -/
def innerNumerator (r t e : ℕ) : Polynomial ℚ :=
  Polynomial.X ^ (2 * e + 1) *
    (∏ j ∈ Finset.Ico (poleEnd t) (M t),
      (Polynomial.X - Polynomial.C (↑(j + 1 : ℕ) : ℚ)) *
        (Polynomial.X + Polynomial.C (↑(j + 1 : ℕ) : ℚ))) ^ r

theorem inner_numerator_degree (r t e : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (he : e ≤ 2 * halfDegree r t) :
    (innerNumerator r t e).natDegree + 1 < (2 * poleEnd t + 1) * (cutoff r - r) := by
  let f : ℕ → Polynomial ℚ := fun j =>
    (Polynomial.X - Polynomial.C (↑(j + 1 : ℕ) : ℚ)) *
      (Polynomial.X + Polynomial.C (↑(j + 1 : ℕ) : ℚ))
  have hpair (j : ℕ) : (f j).natDegree ≤ 2 := by
    unfold f
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_add_C] <;> omega
  have hprod :
      (∏ j ∈ Finset.Ico (poleEnd t) (M t), f j).natDegree ≤
        (M t - poleEnd t) * 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.Ico (poleEnd t) (M t), (f j).natDegree :=
        Polynomial.natDegree_prod_le _ f
      _ ≤ ∑ _j ∈ Finset.Ico (poleEnd t) (M t), (2 : ℕ) :=
        Finset.sum_le_sum fun j _ => hpair j
      _ = _ := by simp [Nat.card_Ico]
  have hx : ((Polynomial.X : Polynomial ℚ) ^ (2 * e + 1)).natDegree ≤ 2 * e + 1 := by
    refine Polynomial.natDegree_pow_le.trans ?_
    simp
  have hnum : (innerNumerator r t e).natDegree ≤
      2 * e + 1 + r * ((M t - poleEnd t) * 2) := by
    exact Polynomial.natDegree_mul_le_of_le hx
      (Polynomial.natDegree_pow_le_of_le r hprod)
  obtain ⟨_, _, hcut, _, _⟩ := cutoff_spec r hr h3
  have heq : 4 * halfDegree r t + r * ((M t - poleEnd t) * 2) =
      2 * poleEnd t * (cutoff r - r) := by
    have hu : 4 * (7 * cutoff r - 10 * r) + 12 * r =
        28 * (cutoff r - r) := by omega
    rw [show M t - poleEnd t = 6 * t by unfold M poleEnd; omega]
    unfold poleEnd halfDegree
    calc
      _ = (4 * (7 * cutoff r - 10 * r) + 12 * r) * t := by ring
      _ = _ := by rw [hu]; ring
  rw [add_mul, one_mul, ← heq]
  omega

theorem inner_numerator_eval (r t e : ℕ) (x : ℝ) :
    (innerNumerator r t e).eval₂ (Rat.castHom ℝ) x =
      x ^ (2 * e + 1) *
        (∏ j ∈ Finset.Ico (poleEnd t) (M t),
          (x - (↑(j + 1 : ℕ) : ℝ)) * (x + (↑(j + 1 : ℕ) : ℝ))) ^ r := by
  let f := Polynomial.eval₂RingHom (Rat.castHom ℝ) x
  have hx : f Polynomial.X = x := by
    change Polynomial.eval₂ (Rat.castHom ℝ) x Polynomial.X = x
    rw [Polynomial.eval₂_X]
  have hc (j : ℕ) : f (Polynomial.C (j : ℚ)) = (j : ℝ) := by
    change Polynomial.eval₂ (Rat.castHom ℝ) x (Polynomial.C (j : ℚ)) = (j : ℝ)
    rw [Polynomial.eval₂_C]
    exact map_natCast (Rat.castHom ℝ) j
  change f (innerNumerator r t e) = _
  simp only [innerNumerator, map_mul, map_pow, map_prod, map_add, map_sub, hx, hc]

def innerField (t : ℕ) := Finset.range (2 * poleEnd t + 1)

def innerRow (t n : ℕ) (b : ℕ → ℚ) (x : ℝ) : ℝ :=
  ∑ p ∈ innerField t, (b p : ℝ) / (x - (poleEnd t : ℝ) + (p : ℝ)) ^ n

def InnerFractions (r t e : ℕ) : Prop :=
  ∃ b : ℕ → ℕ → ℚ,
    (∑ p ∈ innerField t, b r p) = 0 ∧
    ∀ x : ℝ, (poleEnd t : ℝ) < |x| →
      weight r t x * (x ^ 2) ^ e =
      ∑ s ∈ Finset.Icc r (cutoff r - 1), innerRow t (s - (r - 1)) (b s) x

theorem inner_clear_weight (r t e : ℕ) (x : ℝ) (hx : (poleEnd t : ℝ) < |x|) :
    weight r t x * (x ^ 2) ^ e =
      (innerNumerator r t e).eval₂ (Rat.castHom ℝ) x /
        D (poleEnd t) x ^ (cutoff r - r) := by
  have ha : poleEnd t ≤ M t := by unfold poleEnd M; omega
  have hp := D_ne (poleEnd t) x hx
  have hqr : r ≤ cutoff r := by unfold cutoff; omega
  rw [inner_numerator_eval]
  change weight r t x * (x ^ 2) ^ e =
    x ^ (2 * e + 1) * outer (poleEnd t) (M t) x ^ r / _
  unfold weight
  rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp),
    D_factor (poleEnd t) (M t) x ha, mul_pow]
  calc
    _ = x ^ (2 * e + 1) * outer (poleEnd t) (M t) x ^ r *
        (D (poleEnd t) x ^ r * D (poleEnd t) x ^ (cutoff r - r)) := by ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le hqr]

/-- At the pole a(i), remove its own factor and Taylor-expand the quotient. -/
def poleSeries {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℚ) (n : ℕ)
    (N : Polynomial ℚ) (i : ι) : PowerSeries ℚ :=
  ((Polynomial.taylor (a i) N : Polynomial ℚ) : PowerSeries ℚ) *
    (∏ j ∈ Finset.univ.erase i, (PowerSeries.C (a i - a j) + PowerSeries.X) ^ n)⁻¹

theorem poleSeries_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℚ)
    (ha : Function.Injective a) (n : ℕ) (N : Polynomial ℚ) (i : ι) :
    poleSeries a n N i *
        (∏ j ∈ Finset.univ.erase i, (PowerSeries.C (a i - a j) + PowerSeries.X) ^ n) =
      ((Polynomial.taylor (a i) N : Polynomial ℚ) : PowerSeries ℚ) := by
  let Q : ι → PowerSeries ℚ := fun i =>
    ∏ j ∈ Finset.univ.erase i, (PowerSeries.C (a i - a j) + PowerSeries.X) ^ n
  have hQ : ∀ i, PowerSeries.constantCoeff (Q i) ≠ 0 := by
    intro i
    unfold Q
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    rw [map_pow, map_add, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, add_zero]
    exact pow_ne_zero _ (sub_ne_zero.mpr (ha.ne (Finset.mem_erase.mp hj).1.symm))
  change (((Polynomial.taylor (a i) N : Polynomial ℚ) : PowerSeries ℚ) * (Q i)⁻¹) *
    Q i = _
  rw [mul_assoc, PowerSeries.inv_mul_cancel _ (hQ i), mul_one]

/-- The witness in real_fractions, retained as an explicit series. -/
theorem real_fractions_series {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℚ) (ha : Function.Injective a) (n : ℕ) (hn : 1 ≤ n)
    (N : Polynomial ℚ) (hN : N.natDegree + 1 < ∑ _i : ι, n) :
    (∑ i, PowerSeries.coeff (n - 1) (poleSeries a n N i)) = 0 ∧
      ∀ x : ℝ, (∀ i, x - (a i : ℝ) ≠ 0) →
      N.eval₂ (Rat.castHom ℝ) x / ∏ i, (x - (a i : ℝ)) ^ n =
        ∑ i, ∑ j ∈ Finset.range n,
          ((PowerSeries.coeff j (poleSeries a n N i) : ℚ) : ℝ) / (x - (a i : ℝ)) ^ (n - j) := by
  let g : ι → PowerSeries ℚ := poleSeries a n N
  have hg := poleSeries_mul a ha n N
  constructor
  · exact OddZeta.sum_residues_eq_zero_of_expansions a ha (fun _ => n)
      (fun _ => hn) N hN g hg
  intro x hx
  let E := Polynomial.eval₂RingHom (Rat.castHom ℝ) x
  have ex : E Polynomial.X = x := by simp [E]
  have ec : ∀ y : ℚ, E (Polynomial.C y) = (y : ℝ) := fun y => by simp [E]
  have h := congrArg E (OddZeta.eq_sum_of_expansions a ha (fun _ => n)
    N (Nat.lt_of_succ_lt hN) g hg)
  simp only [map_sum, map_mul, map_prod, map_pow, map_sub, ex, ec] at h
  change E N / _ = ∑ i, ∑ j ∈ Finset.range n,
    ((PowerSeries.coeff j (g i) : ℚ) : ℝ) / (x - (a i : ℝ)) ^ (n - j)
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hne : ∏ j ∈ Finset.univ.erase i, (x - (a j : ℝ)) ^ n ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hx j)
  rw [← Finset.mul_prod_erase Finset.univ (fun j => (x - (a j : ℝ)) ^ n)
    (Finset.mem_univ i), mul_div_mul_right _ _ hne, Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [div_eq_div_iff (pow_ne_zero _ (hx i)) (pow_ne_zero _ (hx i)),
    mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.mem_range.mp hj).le]

def innerPole (t : ℕ) (i : Fin (2 * poleEnd t + 1)) : ℚ :=
  (poleEnd t : ℚ) - (i.val : ℚ)

def innerSeries (r t e : ℕ) (i : Fin (2 * poleEnd t + 1)) : PowerSeries ℚ :=
  poleSeries (innerPole t) (cutoff r - r) (innerNumerator r t e) i

theorem innerPole_injective (t : ℕ) : Function.Injective (innerPole t) := by
  intro i j h
  have hc : (i.val : ℚ) = j.val := sub_right_inj.mp h
  exact Fin.ext (by exact_mod_cast hc)

theorem innerSeries_mul (r t e : ℕ) (i : Fin (2 * poleEnd t + 1)) :
    innerSeries r t e i * (∏ j ∈ Finset.univ.erase i,
      (PowerSeries.C (innerPole t i - innerPole t j) + PowerSeries.X) ^ (cutoff r - r)) =
      ((Polynomial.taylor (innerPole t i) (innerNumerator r t e) : Polynomial ℚ) :
        PowerSeries ℚ) :=
  poleSeries_mul (innerPole t) (innerPole_injective t) _ _ i

def innerCoeff (r t e s p : ℕ) : ℚ :=
  if h : p < 2 * poleEnd t + 1 then
    PowerSeries.coeff (cutoff r - 1 - s) (innerSeries r t e ⟨p,h⟩)
  else 0

theorem inner_fractions_explicit (r t e : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (he : e ≤ 2 * halfDegree r t) :
    (∑ p ∈ innerField t, innerCoeff r t e r p) = 0 ∧
    ∀ x : ℝ, (poleEnd t : ℝ) < |x| →
      weight r t x * (x ^ 2) ^ e =
      ∑ s ∈ Finset.Icc r (cutoff r - 1),
        innerRow t (s - (r - 1)) (innerCoeff r t e s) x := by
  let L := 2 * poleEnd t + 1
  let a : Fin L → ℚ := fun i => (poleEnd t : ℚ) - (i.val : ℚ)
  have ha : Function.Injective a := by
    intro i j h
    have hc : (i.val : ℚ) = j.val := sub_right_inj.mp h
    exact Fin.ext (by exact_mod_cast hc)
  let n := cutoff r - r
  have hq : r < cutoff r := by unfold cutoff; omega
  have hn : 1 ≤ n := by unfold n; omega
  have hdeg : (innerNumerator r t e).natDegree + 1 < ∑ _i : Fin L, n := by
    simpa [L, n] using inner_numerator_degree r t e hr h3 he
  obtain ⟨hB, hreal⟩ := real_fractions_series a ha n hn (innerNumerator r t e) hdeg
  let B : Fin L → ℕ → ℚ := fun i j =>
    PowerSeries.coeff j (poleSeries a n (innerNumerator r t e) i)
  let b : ℕ → ℕ → ℚ := fun s p =>
    if h : p < L then B ⟨p,h⟩ (cutoff r - 1 - s) else 0
  have hb (s : ℕ) (i : Fin L) : b s i.val = B i (cutoff r - 1 - s) := by
    simp [b, i.isLt]
  change (∑ p ∈ innerField t, b r p) = 0 ∧
    ∀ x : ℝ, (poleEnd t : ℝ) < |x| →
      weight r t x * (x ^ 2) ^ e =
      ∑ s ∈ Finset.Icc r (cutoff r - 1), innerRow t (s - (r - 1)) (b s) x
  constructor
  · change ∑ p ∈ Finset.range L, b r p = 0
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hb, show cutoff r - 1 - r = n - 1 by unfold n; omega]
    exact hB
  intro x hx
  have hx' (i : Fin L) : x - (a i : ℝ) = x - (poleEnd t : ℝ) + (i.val : ℝ) := by
    simp only [a, Rat.cast_sub, Rat.cast_natCast]
    ring
  have hd : D (poleEnd t) x = ∏ i : Fin L, (x - (a i : ℝ)) := by
    simp_rw [hx']
    rw [D_range]
    exact (Fin.prod_univ_eq_prod_range (fun j : ℕ => x - (poleEnd t : ℝ) + (j : ℝ)) L).symm
  have hne : ∀ i, x - (a i : ℝ) ≠ 0 := by
    have hn' := D_ne (poleEnd t) x hx
    rw [hd] at hn'
    exact fun i => Finset.prod_ne_zero_iff.mp hn' i (Finset.mem_univ _)
  rw [inner_clear_weight r t e x hx, hd, ← Finset.prod_pow, hreal x hne]
  unfold innerRow innerField
  conv_rhs => rw [Finset.sum_comm]
  change (∑ i : Fin L, ∑ j ∈ Finset.range n,
    (B i j : ℝ) / (x - (a i : ℝ)) ^ (n - j)) =
      ∑ p ∈ Finset.range L, ∑ s ∈ Finset.Icc r (cutoff r - 1),
        (b s p : ℝ) / (x - (poleEnd t : ℝ) + (p : ℝ)) ^ (s - (r - 1))
  conv_rhs => rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [hb, hx']
  exact reverse_pole_sum r (cutoff r) (by omega) hq.le (B i) _

theorem inner_fractions (r t e : ℕ) (hr : Odd r) (h3 : 3 ≤ r)
    (he : e ≤ 2 * halfDegree r t) : InnerFractions r t e :=
  ⟨innerCoeff r t e, inner_fractions_explicit r t e hr h3 he⟩

end UniformOddZeta
