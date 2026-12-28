import GL2EligibleCriterion.Spine.Remainder

/-!
BX09. Construct the majorant for the negative derivative by multiplying
the ordinary and logarithmic Euler series where both converge absolutely.
The pair (1,n+1) in the convolution accounts for a full power fiber.
-/

set_option autoImplicit false
noncomputable section

namespace GL2RankinSelbergProducts.Forward
open GL2Improvement GL2PairingData
open scoped ComplexOrder Classical

variable {V : Type*}

/-- The two far-right expansions of a diagonal Euler product. -/
structure OrdinaryDiagonal (R : Places V) (f : V × ℕ → ℝ) (L : ℂ → ℂ) where
  a : ℕ → ℂ
  nonnegative : 0 ≤ a
  unit : a 1 = 1
  c : ℝ
  ordinary : ∀ z : ℂ, c < z.re → LSeriesHasSum a z (L z)
  logarithmic : ∀ z : ℂ, c < z.re →
    L z ≠ 0 ∧ HasSum (term R f f z) (-(deriv L z) / L z)

variable {R : Places V} {f : V × ℕ → ℝ} {L : ℂ → ℂ}

/-- Regroup just one convergent series, without assuming convergence on
the entire half-plane to which it will later be continued. -/
private theorem grouped_series_at {z y : ℂ} (h : HasSum (term R f f z) y) :
    LSeriesHasSum (GL2WienerIkehara.coeff (grouped R f f)) z y := by
  unfold LSeriesHasSum
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, LSeries.term_zero, sub_zero, GL2WienerIkehara.term_succ]
  refine (h.tsum_fiberwise (powerIndex R)).congr_fun ?_
  intro n
  have he : powerIndex R ⁻¹' ({n} : Set ℕ) = (powerFiber R n : Set (V × ℕ)) := by
    ext i
    exact (mem_powerFiber R i n).symm
  have hf : (∑' i : powerIndex R ⁻¹' ({n} : Set ℕ), term R f f z i) =
      ∑ i ∈ powerFiber R n, term R f f z i :=
    (tsum_congr_set_coe (term R f f z) he).trans (Finset.tsum_subtype' _ (term R f f z))
  rw [hf, grouped, Complex.ofReal_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : (R.q i.1 : ℝ) ^ (i.2 + 1) = (n : ℝ) + 1 := by
    rw [← Nat.cast_pow, ← powerIndex_succ, (mem_powerFiber R i n).mp hi,
      Nat.cast_add, Nat.cast_one]
  rw [term, hp]

private theorem convolution_bounds {a b : ℕ → ℂ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a 1 = 1) :
    0 ≤ LSeries.convolution a b ∧
      ∀ n : ℕ, b (n + 1) ≤ LSeries.convolution a b (n + 1) := by
  rw [LSeries.convolution_def]
  have hpos (p : ℕ × ℕ) : 0 ≤ a p.1 * b p.2 := mul_nonneg (ha _) (hb _)
  constructor
  · intro n
    exact Finset.sum_nonneg fun p _ => hpos p
  · intro n
    have hm : (1, n + 1) ∈ (n + 1).divisorsAntidiagonal :=
      Nat.mem_divisorsAntidiagonal.mpr ⟨one_mul _, Nat.succ_ne_zero n⟩
    have h := Finset.single_le_sum (f := fun p : ℕ × ℕ => a p.1 * b p.2)
      (fun p _ => hpos p) hm
    simpa only [hu, one_mul] using h

/-- The diagonal far-right identity is already part of the expansion. -/
theorem OrdinaryDiagonal.far (O : OrdinaryDiagonal R f L) :
    ∃ c : ℝ, ∀ z : ℂ, c < z.re →
      L z ≠ 0 ∧ -(deriv L z) / L z = ∑' i, term R f f z i := by
  refine ⟨O.c, ?_⟩
  intro z hz
  obtain ⟨hne, hs⟩ := O.logarithmic z hz
  exact ⟨hne, hs.tsum_eq.symm⟩

/-- Build both the positive derivative coefficients and their domination
of the grouped prime powers from the original pair of expansions. -/
def OrdinaryDiagonal.majorant (O : OrdinaryDiagonal R f L) : Majorant R f (-(deriv L)) := by
  let b := GL2WienerIkehara.coeff (grouped R f f)
  have hb : 0 ≤ b := by
    intro n
    cases n with
    | zero => simp [b, GL2WienerIkehara.coeff, GL2WienerIkehara.shifted]
    | succ n =>
      change 0 ≤ (grouped R f f n : ℂ)
      apply Complex.zero_le_real.mpr
      exact Finset.sum_nonneg fun i _ =>
        mul_nonneg (R.weight_nonneg i) (mul_self_nonneg (f i))
  have hbounds := convolution_bounds O.nonnegative hb O.unit
  have hs (z : ℂ) (hz : O.c < z.re) :
      LSeriesHasSum (LSeries.convolution O.a b) z (-(deriv L z)) := by
    obtain ⟨hne, he⟩ := O.logarithmic z hz
    have h := (O.ordinary z hz).convolution (grouped_series_at he)
    rw [mul_comm (L z), div_mul_cancel₀ _ hne] at h
    exact h
  refine {
    a := LSeries.convolution O.a b
    c := O.c
    nonnegative := hbounds.1
    dominates := hbounds.2
    bound := ?_
    matchesSeries := ?_ }
  · apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    intro x hx
    exact (hs (x : ℂ) (by simpa only [Complex.ofReal_re] using hx)).LSeriesSummable
  · intro z hz
    exact (hs z hz).LSeries_eq.symm

end GL2RankinSelbergProducts.Forward
end
