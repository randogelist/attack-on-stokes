import EmporerAllDimensions.Spine.BX01
import EmporerAllDimensions.Spine.BX02
import EmporerAllDimensions.Spine.BX03

/-!
The periodic face of the array range. The residual lattice in dimension zero
has exactly one element. Compare all square levels with all absolute moments
before transporting reality, transversality and the missing constant mode.
-/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.PeriodicRange

open AttackOnStokes.Bridges.D2_TORUS
open scoped BigOperators ComplexConjugate

variable {d : ℕ}

/-- Drop the trivial residual index without changing the multiplicity of a sum. -/
def pair (d : ℕ) : Lattice d ≃ PairIndex d 0 where
  toFun k := (k, 0)
  invFun p := p.1
  left_inv _ := rfl
  right_inv p := Prod.ext rfl (Subsingleton.elim _ _)

def toPrime (P : Primes d) (A : Coeff d 0) : P.Arithmetic :=
  fun g i => A i (P.valuation g) 0

def amplitude (A : Coeff d 0) (k : Lattice d) : ℝ :=
  BX03.length₂ (fun i => ‖A i k 0‖)

def radius (k : Lattice d) : ℝ :=
  BX03.length₂ (fun j => |(k j : ℝ)|)

def weighted (A : Coeff d 0) (m : ℕ) (k : Lattice d) : ℝ :=
  BX02.radial k ^ m * amplitude A k

private theorem amp_nonneg (A : Coeff d 0) (k : Lattice d) :
    0 ≤ amplitude A k := Real.sqrt_nonneg _

private theorem amp_sq (A : Coeff d 0) (k : Lattice d) :
    amplitude A k ^ 2 = ∑ i, ‖A i k 0‖ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖A i k 0‖)

private theorem radial_sq (k : Lattice d) : BX02.radial k ^ 2 = weightSq k :=
  Real.sq_sqrt (by unfold weightSq; positivity)

/-- The two weights differ by bounded factors independent of the dimension. -/
theorem compare_weights (k : Lattice d) :
    1 + radius k ≤ 2 * BX02.radial k ∧
    BX02.radial k ≤ 2 * Real.pi * (1 + radius k) := by
  have hr : 0 ≤ radius k := Real.sqrt_nonneg _
  have hw : 0 ≤ BX02.radial k := Real.sqrt_nonneg _
  have hc := AttackOnStokes.Bridges.FourierScale.one_le_four_pi_sq
  have he : BX02.radial k ^ 2 = 1 + 4 * Real.pi ^ 2 * radius k ^ 2 := by
    rw [radial_sq]
    unfold weightSq radius BX03.length₂
    rw [Real.sq_sqrt (Finset.sum_nonneg (fun j _ => sq_nonneg |(k j : ℝ)|))]
    simp only [sq_abs]
  constructor
  · have hl : radius k ≤ BX02.radial k := by
      apply (sq_le_sq₀ hr hw).mp
      rw [he]
      linarith [le_mul_of_one_le_left (sq_nonneg (radius k)) hc]
    linarith [(BX02.weight_lower k).1]
  · apply (sq_le_sq₀ hw (show 0 ≤ 2 * Real.pi * (1 + radius k) by positivity)).mp
    rw [he]
    calc
      _ ≤ 4 * Real.pi ^ 2 + 4 * Real.pi ^ 2 * radius k ^ 2 := add_le_add hc le_rfl
      _ ≤ 4 * Real.pi ^ 2 + 4 * Real.pi ^ 2 * radius k ^ 2 +
          8 * Real.pi ^ 2 * radius k := le_add_of_nonneg_right (by positivity)
      _ = _ := by ring

theorem level_iff_square (A : Coeff d 0) (m : ℕ) :
    Summable (levelTerm A m) ↔ Summable (fun k => weighted A m k ^ 2) := by
  have h : levelTerm A m ∘ pair d = fun k => weighted A m k ^ 2 := by
    funext k
    change weightSq k ^ m * (∑ i, ‖A i k 0‖ ^ 2) = (BX02.radial k ^ m * amplitude A k) ^ 2
    rw [mul_pow, ← pow_mul, Nat.mul_comm m 2, pow_mul, radial_sq, amp_sq]
  rw [← (pair d).summable_iff, h]

private theorem weighted_nonneg (A : Coeff d 0) (m : ℕ) (k : Lattice d) :
    0 ≤ weighted A m k :=
  mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) m) (amp_nonneg A k)

private theorem weighted_nat (A : Coeff d 0) (m : ℕ) :
    BX02.weightedTerm BX02.radial (m : ℝ) (amplitude A) = weighted A m := by
  funext k
  unfold BX02.weightedTerm weighted
  rw [Real.rpow_natCast, abs_of_nonneg (amp_nonneg A k)]

/-- Use one integer derivative loss q > d/2 only in the square-to-absolute direction. -/
theorem levels_iff_weighted (A : Coeff d 0) :
    AllLevels A ↔ ∀ m : ℕ, Summable (weighted A m) := by
  constructor
  · intro h m
    let q := d / 2 + 1
    have hq : d < 2 * q := by unfold q; omega
    have he : Summable (BX02.energyTerm BX02.radial ((m : ℝ) + (q : ℝ)) (amplitude A)) := by
      unfold BX02.energyTerm
      rw [← Nat.cast_add, weighted_nat]
      exact (level_iff_square A (m + q)).mp (h (m + q))
    rw [← weighted_nat]
    exact (BX02.infinite_weighted_bound (W := BX02.radial (d := d))
      (fun k => zero_lt_one.trans_le (BX02.weight_lower k).1)
      m q (amplitude A) (BX02.lattice_loss d q hq) he).1
  · intro h m
    apply (level_iff_square A m).mpr
    refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_
      ((h m).mul_left (∑' k, weighted A m k))
    intro k
    rw [sq]
    exact mul_le_mul_of_nonneg_right
      ((h m).le_tsum k (fun j _ => weighted_nonneg A m j)) (weighted_nonneg A m k)

private theorem compare_sums (A : Coeff d 0) (m : ℕ) {u v : Lattice d → ℝ} (C : ℝ)
    (hu : ∀ k, 0 ≤ u k) (hle : ∀ k, u k ≤ C * v k)
    (hv : Summable (fun k => v k ^ m * amplitude A k)) :
    Summable (fun k => u k ^ m * amplitude A k) := by
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (pow_nonneg (hu k) m) (amp_nonneg A k)) ?_ (hv.mul_left (C ^ m))
  intro k
  rw [← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hu k) (hle k) m) (amp_nonneg A k)

theorem weighted_iff_mass (P : Primes d) (A : Coeff d 0) (m : ℕ) :
    Summable (weighted A m) ↔ Summable (BX03.mass P m (toPrime P A)) := by
  have h : BX03.mass P m (toPrime P A) ∘ P.index =
      fun k => (1 + radius k) ^ m * amplitude A k := by
    funext k
    simp only [Function.comp_apply, BX03.mass, toPrime, P.valuation_index,
      BX03.radialWeight, radius, amplitude]
  rw [← P.index.summable_iff, h]
  exact ⟨compare_sums A m (u := fun k => 1 + radius k) (v := BX02.radial) 2
      (fun _ => add_nonneg zero_le_one (Real.sqrt_nonneg _)) (fun k => (compare_weights k).1),
    compare_sums A m (u := BX02.radial) (v := fun k => 1 + radius k) (2 * Real.pi)
      (fun _ => Real.sqrt_nonneg _) (fun k => (compare_weights k).2)⟩

theorem levels_iff_moments (P : Primes d) (A : Coeff d 0) :
    AllLevels A ↔ ∀ m : ℕ, Summable (BX03.mass P m (toPrime P A)) :=
  (levels_iff_weighted A).trans (forall_congr' (weighted_iff_mass P A))

/-- The full raw array conditions (R1)–(R4), including the exact zero-mode convention. -/
theorem admissible_iff (P : Primes d) (A : Coeff d 0) :
    Admissible A ↔ BX03.Admissible P (toPrime P A) := by
  constructor
  · rintro ⟨hl, hr, ht, h0⟩
    refine ⟨(levels_iff_moments P A).mp hl, ?_, ?_, ?_⟩
    · intro i
      simpa only [toPrime, P.valuation_one] using h0 rfl i
    · intro g i
      simp only [toPrime, P.valuation_inv]
      exact hr i (P.valuation g) 0
    · intro g
      exact (transverse_periodic A).mp ht (P.valuation g)
  · rintro ⟨hm, h0, hr, ht⟩
    refine ⟨(levels_iff_moments P A).mpr hm, ?_, (transverse_periodic A).mpr ?_, ?_⟩
    · intro i k n
      rw [Subsingleton.elim n (0 : Lattice 0)]
      have hs := hr (P.index k) i
      simp only [toPrime, P.valuation_inv, P.valuation_index] at hs
      exact hs
    · intro k
      simpa only [toPrime, P.valuation_index] using ht (P.index k)
    · intro _ i
      simpa only [toPrime, P.valuation_one] using h0 i

theorem raw_range (P : Primes d) (A : Coeff d 0) :
    Admissible A ↔ ∃! u : physicalSpace d, ∀ g i,
      BX03.cubeCoefficient P u.val g i = A i (P.valuation g) 0 :=
  (admissible_iff P A).trans (BX03.euclidean_raw_range P (toPrime P A))

/-- Unordered synthesis on the original pair index, with no constraint argument on A. -/
theorem synthesis (P : Primes d) (A : Coeff d 0) (u : physicalSpace d)
    (h : ∀ g i, BX03.cubeCoefficient P u.val g i = A i (P.valuation g) 0)
    (x : Residual d) (i : Fin d) :
    HasSum (fun p : PairIndex d 0 => A i p.1 p.2 * BX01.wave (a := d) (b := 0) p.1 p.2 x)
      ((u.val (BX03.torusPoint x) i : ℝ) : ℂ) := by
  have hs := BX03.synthesis_lift P (fourierLinearEquiv P u) x i
  rw [(fourierLinearEquiv P).symm_apply_apply] at hs
  apply (pair d).hasSum_iff.mp
  have hk := P.index.hasSum_iff.mpr hs
  change HasSum (fun k : Lattice d => A i k 0 * BX01.wave (a := d) (b := 0) k 0 x) _
  simpa only [Function.comp_def, BX03.analysis, h, P.valuation_index,
    BX01.wave_periodic, BX03.character] using hk

end EmporerAllDimensions.PeriodicRange
end
