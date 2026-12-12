import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.WeightedCancellation
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.RationalPhase
import BKQRH_ODD_ZETA_IRRATIONALITY.Spine.MomentLimits

/-!
The harmonic tail estimate is deterministic. The second input is an
unweighted polynomial equidistribution statement on fixed progressions.
Neither input refers to a zero of a zeta function or to a pair average.
-/

noncomputable section
namespace BKQ
open Filter
open scoped Topology ComplexConjugate

def multiplier (k : ℕ) : Polynomial ℤ :=
  Polynomial.X ^ (3 * (k + 1) - 1) * (Polynomial.X - 1)

def polyValue (P : Polynomial ℤ) (p : ℕ) : ℝ := ((P.eval (p : ℤ) : ℤ) : ℝ)

def modelPhase (k : ℕ) (α : ℝ) (P : Polynomial ℤ) (D p : ℕ) : ℝ :=
  α * polyValue (multiplier k) p - polyValue P p / (D : ℝ)

def harmonicTail (k p : ℕ) : ℝ :=
  ∑' m : ℕ, 1 / (((m + p : ℕ) : ℝ) ^ oddOrder k)

/-- Polynomial approximation of the harmonic tail with denominators cleared.
There is no primality constraint on the argument tending to infinity. -/
def TailExpansion : Prop :=
  ∀ k : ℕ, ∃ (P : Polynomial ℤ) (D : ℕ), 0 < D ∧ P.natDegree ≤ k + 1 ∧
    Tendsto (fun p => polyValue (multiplier k) p * harmonicTail k p -
      polyValue P p / (D : ℝ)) atTop (𝓝 0)

/-- Only the degree 3(k+1) polynomial family is required. Each level h is
a single fixed progression modulo lcm((j+1)!, oddOrder(k)^(h+1)). -/
def ProgressionWeyl : Prop :=
  ∀ (k j : ℕ) (α : ℝ), Irrational α →
    ∀ (P : Polynomial ℤ) (D : ℕ), 0 < D → P.natDegree ≤ k + 1 →
      ∀ l : ℤ, l ≠ 0 → LevelCancellation k j (fun p => phaseChar l (modelPhase k α P D p))

theorem harmonic_split (k p : ℕ) (hp : 1 ≤ p) :
    (∑ m ∈ Finset.Ico 1 p, 1 / (m : ℝ) ^ oddOrder k) + harmonicTail k p = oddValue k := by
  let f (m : ℕ) : ℝ := 1 / (m : ℝ) ^ oddOrder k
  have hg : 1 < oddOrder k := by unfold oddOrder; omega
  have hf : Summable f := Real.summable_one_div_nat_pow.mpr hg
  have hζ : (∑' m, f m) = oddValue k := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_tsum, ← zeta_eq_oddValue, zeta_nat_eq_tsum_of_gt_one hg]
    apply tsum_congr
    intro m
    simp [f]
  have h0 : f 0 = 0 := by
    have hg' : oddOrder k ≠ 0 := by omega
    simp [f, hg']
  have hI : (∑ m ∈ Finset.Ico 1 p, f m) = ∑ m ∈ Finset.range p, f m := by
    rw [Finset.sum_Ico_eq_sub _ hp, Finset.sum_range_one, h0, sub_zero]
  change (∑ m ∈ Finset.Ico 1 p, f m) + (∑' m, f (m+p)) = _
  rw [hI, hf.sum_add_tsum_nat_add p, hζ]

theorem phase_expansion (ht : TailExpansion) (k : ℕ) :
    ∃ (P : Polynomial ℤ) (D : ℕ), 0 < D ∧ P.natDegree ≤ k + 1 ∧
      Tendsto (fun p => primePhase k p - modelPhase k (oddValue k) P D p) atTop (𝓝 0) := by
  obtain ⟨P, D, hd, hn, h⟩ := ht k
  refine ⟨P, D, hd, hn, ?_⟩
  have he : Tendsto (fun p => -(polyValue (multiplier k) p * harmonicTail k p -
      polyValue P p / (D : ℝ))) atTop (𝓝 0) := by simpa only [neg_zero] using h.neg
  apply he.congr'
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
  have hmul : polyValue (multiplier k) p =
      (p : ℝ) ^ (3 * (k+1) - 1) * ((p : ℝ) - 1) := by
    simp [polyValue, multiplier]
  unfold modelPhase primePhase
  rw [← harmonic_split k p hp, hmul]
  ring

/-- Rational leading coefficient and rational correction share one
denominator. All subsequent j work for every nonzero frequency. -/
theorem rational_model (k : ℕ) (r : ℚ) (P : Polynomial ℤ)
    (D : ℕ) (hd : 0 < D) :
    ∃ (T : Polynomial ℤ) (d : ℕ), 0 < d ∧
      modelPhase k (r : ℝ) P D = fun p => ((T.eval (p : ℤ) : ℤ) : ℝ) / (d : ℝ) := by
  let T := Polynomial.C (r.num * (D : ℤ)) * multiplier k - Polynomial.C (r.den : ℤ) * P
  refine ⟨T, r.den * D, Nat.mul_pos r.den_pos hd, ?_⟩
  funext p
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hr : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
  rw [modelPhase, Rat.cast_def]
  simp only [T, polyValue, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  field_simp <;> ring

private theorem sq_limit (k j : ℕ) (l : ℤ) {z : ℂ}
    (ht : Tendsto (fun X => primeMoment k j X l) atTop (𝓝 z)) :
    Tendsto (fun X => momentSq k j X l) atTop (𝓝 ((‖z‖ : ℂ) ^ 2)) := by
  have hs := Filter.tendsto_ofReal_iff.mpr (ht.norm.pow 2)
  simpa only [momentSq, Complex.mul_conj', Complex.ofReal_pow] using hs

theorem moments_of_polynomial_inputs (ht : TailExpansion) (hw : ProgressionWeyl) :
    MomentLaw := by
  constructor
  · intro k hk j l hl
    obtain ⟨P, D, hd, hn, he⟩ := phase_expansion ht k
    have hg := weighted_cancel k j l (modelPhase k (oddValue k) P D)
      (hw k j (oddValue k) hk P D hd hn l hl)
    have hlim : Tendsto (fun X => primeMoment k j X l) atTop (𝓝 0) :=
      perturb_moment k j l he hg
    simpa using sq_limit k j l hlim
  · intro k hk
    obtain ⟨P, D, hd, _, he⟩ := phase_expansion ht k
    obtain ⟨r, hr⟩ := exists_rat_of_not_irrational hk
    obtain ⟨T, d, hpos, hm⟩ := rational_model k r P D hd
    rw [hr, hm] at he
    filter_upwards [rational_moment k T d hpos] with j hj
    intro l _
    obtain ⟨z, hz, hg⟩ := hj l
    have hlim : Tendsto (fun X => primeMoment k j X l) atTop (𝓝 z) :=
      perturb_moment k j l he hg
    simpa only [hz, Complex.ofReal_one, one_pow] using sq_limit k j l hlim

end BKQ
end
