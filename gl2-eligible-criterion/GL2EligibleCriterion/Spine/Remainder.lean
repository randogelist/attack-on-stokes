import GL2EligibleCriterion.Spine.Sum

/-!
BX09. Subtraction of an arbitrary finite collection of prime powers.
The ordinary coefficient at n+1 must dominate the whole fiber at n.
This keeps different places of the same norm and all their contributions.
-/

set_option autoImplicit false
noncomputable section

namespace GL2RankinSelbergProducts.Forward
open GL2Improvement GL2PairingData
open scoped ComplexOrder Classical

/-- An absolutely convergent ordinary series with nonnegative coefficients
representing a function in some right half-plane. -/
def FarPositive (F : ℂ → ℂ) : Prop :=
  ∃ (a : ℕ → ℂ) (c : ℝ), 0 ≤ a ∧ LSeries.abscissaOfAbsConv a ≤ c ∧
    {z : ℂ | c < z.re}.EqOn F (LSeries a)

variable {V : Type*}

/-- For the negative derivative of a diagonal L-function the Euler
convolution contains the grouped logarithmic derivative coefficients
through the constant coefficient of the ordinary Euler product. -/
structure Majorant (R : Places V) (f : V × ℕ → ℝ) (F : ℂ → ℂ) where
  a : ℕ → ℂ
  c : ℝ
  nonnegative : 0 ≤ a
  bound : LSeries.abscissaOfAbsConv a ≤ c
  matchesSeries : {z : ℂ | c < z.re}.EqOn F (LSeries a)
  dominates : ∀ n : ℕ, (grouped R f f n : ℂ) ≤ a (n + 1)

private def finiteRow (R : Places V) (f : V × ℕ → ℝ) (s : Finset (V × ℕ)) (n : ℕ) : ℝ :=
  ∑ i ∈ s.filter (fun i => powerIndex R i = n), R.weight i * (f i * f i)

private theorem finiteRow_le (R : Places V) (f : V × ℕ → ℝ) (s : Finset (V × ℕ)) (n : ℕ) :
    finiteRow R f s n ≤ grouped R f f n := by
  unfold finiteRow grouped
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact (mem_powerFiber R i n).mpr (Finset.mem_filter.mp hi).2
  · intro i _ _
    exact mul_nonneg (R.weight_nonneg i) (mul_self_nonneg (f i))

/-- The selected terms give a Dirichlet polynomial at every complex argument.
The predecessor indexing disappears exactly once, in the shift to LSeries. -/
private theorem finite_series (R : Places V) (f : V × ℕ → ℝ) (s : Finset (V × ℕ)) (z : ℂ) :
    LSeriesHasSum (GL2WienerIkehara.coeff (finiteRow R f s)) z
      (∑ i ∈ s, term R f f z i) := by
  let P := s.image (powerIndex R)
  have hmap : ∀ i ∈ s, powerIndex R i ∈ P := fun i hi => Finset.mem_image_of_mem _ hi
  have he : (∑ i ∈ s, term R f f z i) =
      ∑ n ∈ P, (finiteRow R f s n : ℂ) *
        Complex.exp (-z * (Real.log ((n : ℝ) + 1) : ℂ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmap (term R f f z)]
    apply Finset.sum_congr rfl
    intro n _
    rw [finiteRow, Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    have hn : powerIndex R i = n := (Finset.mem_filter.mp hi).2
    have hp : (R.q i.1 : ℝ) ^ (i.2 + 1) = (n : ℝ) + 1 := by
      rw [← Nat.cast_pow, ← powerIndex_succ, hn, Nat.cast_add, Nat.cast_one]
    rw [term, hp]
  unfold LSeriesHasSum
  rw [← hasSum_nat_add_iff' 1, he]
  simp only [Finset.sum_range_one, LSeries.term_zero, sub_zero, GL2WienerIkehara.term_succ]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  have hempty : s.filter (fun i => powerIndex R i = n) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨his, hie⟩ := Finset.mem_filter.mp hi
    exact hn (Finset.mem_image.mpr ⟨i, his, hie⟩)
  simp [finiteRow, hempty]

variable {R : Places V} {f : V × ℕ → ℝ} {F : ℂ → ℂ}

/-- One majorant gives all finite remainders with the same abscissa bound. -/
theorem Majorant.remainder (M : Majorant R f F) (s : Finset (V × ℕ)) :
    FarPositive (fun z => F z - ∑ i ∈ s, term R f f z i) := by
  let b := GL2WienerIkehara.coeff (finiteRow R f s)
  have hle (n : ℕ) : b n ≤ M.a n := by
    cases n with
    | zero =>
      simpa only [b, GL2WienerIkehara.coeff, GL2WienerIkehara.shifted, Complex.ofReal_zero]
        using (show 0 ≤ M.a 0 from M.nonnegative 0)
    | succ n =>
      change (finiteRow R f s n : ℂ) ≤ M.a (n + 1)
      exact (Complex.real_le_real.mpr (finiteRow_le R f s n)).trans (M.dominates n)
  have hs (z : ℂ) (hz : M.c < z.re) :
      LSeriesHasSum (M.a - b) z (F z - ∑ i ∈ s, term R f f z i) := by
    have hc : LSeriesSummable M.a z :=
      LSeriesSummable_of_abscissaOfAbsConv_lt_re
        (M.bound.trans_lt (EReal.coe_lt_coe_iff.mpr hz))
    have hF : F z = LSeries M.a z := M.matchesSeries hz
    rw [hF]
    exact hc.LSeriesHasSum.sub (finite_series R f s z)
  refine ⟨M.a - b, M.c, ?_, ?_, ?_⟩
  · intro n
    exact sub_nonneg.mpr (hle n)
  · apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro x hx
    exact (hs (x : ℂ) (by simpa only [Complex.ofReal_re] using hx)).LSeriesSummable
  · intro z hz
    exact (hs z hz).LSeries_eq.symm

end GL2RankinSelbergProducts.Forward
end
