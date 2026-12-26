import EmporerAllDimensions.main
import EmporerAllDimensions.Spine.MixedReality
import EmporerAllDimensions.Spine.MixedPackets
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
Order-zero synthesis on the mixed strip. The only loss is paid in the
cell-centre lattice. Parseval handles the entire inner index at each point.
The bound is uniform over all components, points and finite tail subsets.
-/

set_option autoImplicit false
noncomputable section
namespace EmporerAllDimensions.MixedSynthesis

open Filter MeasureTheory MixedReality
open scoped BigOperators Topology

variable {a b d : ℕ}

private theorem radial_pos (k : Lattice d) : 0 < BX02.radial k :=
  zero_lt_one.trans_le (BX02.weight_lower k).1

def loss (d q : ℕ) : ℝ :=
  ∑' k : Lattice d, BX02.lossTerm BX02.radial (q : ℝ) k

def dual (a b q : ℕ) (x : Residual (a + b)) (p : PairIndex a b) : ℝ :=
  BX02.radial p.1 ^ (-(q : ℝ)) * ‖BX01.wave (a := a) (b := b) p.1 p.2 x‖

theorem dual_square (a b q : ℕ) (hq : a + b < 2 * q) (x : Residual (a + b)) :
    HasSum (fun p => dual a b q x p ^ 2) (loss (a + b) q) := by
  let f := fun p : PairIndex a b => dual a b q x p ^ 2
  have row (k : Lattice (a + b)) :
      HasSum (fun n => f (k,n)) (BX02.lossTerm BX02.radial (q : ℝ) k) := by
    have h := (MixedPackets.wave_parseval a b k x).mul_left
      (BX02.lossTerm BX02.radial (q : ℝ) k)
    simpa only [f, dual, mul_pow, BX02.loss_square (radial_pos (d := a + b)) (q : ℝ),
      mul_one] using h
  have hs : Summable f := by
    refine (summable_prod_of_nonneg (f := f) (fun _ => sq_nonneg _)).mpr
      ⟨fun k => (row k).summable, ?_⟩
    simp_rw [fun k => (row k).tsum_eq]
    exact BX02.lattice_loss (a + b) q hq
  have he : ∑' p, f p = loss (a + b) q := by
    rw [hs.tsum_prod]
    exact tsum_congr fun k => (row k).tsum_eq
  rw [← he]
  exact hs.hasSum

theorem level_nonneg (A : Coeff a b) (q : ℕ) (p : PairIndex a b) :
    0 ≤ levelTerm A q p := by
  unfold levelTerm weightSq
  positivity

private theorem component_le (A : Coeff a b) (i : Fin (a + b)) (q : ℕ) (p : PairIndex a b) :
    BX02.radial p.1 ^ q * ‖A i p.1 p.2‖ ≤ Real.sqrt (levelTerm A q p) := by
  have hr := radial_pos p.1
  apply (sq_le_sq₀ (by positivity : 0 ≤ BX02.radial p.1 ^ q * ‖A i p.1 p.2‖)
    (Real.sqrt_nonneg _)).mp
  have he : BX02.radial p.1 ^ 2 = weightSq p.1 := Real.sq_sqrt (by unfold weightSq; positivity)
  rw [Real.sq_sqrt (level_nonneg A q p), mul_pow, ← pow_mul, Nat.mul_comm q 2, pow_mul, he]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun j _ => sq_nonneg ‖A j p.1 p.2‖) (Finset.mem_univ i))
    (pow_nonneg (by unfold weightSq; positivity) q)

private theorem term_le (A : Coeff a b) (x : Residual (a + b)) (i : Fin (a + b))
    (q : ℕ) (p : PairIndex a b) :
    ‖term a b A x i p‖ ≤ Real.sqrt (levelTerm A q p) * dual a b q x p := by
  have hr := radial_pos p.1
  have hd : 0 ≤ dual a b q x p :=
    mul_nonneg (Real.rpow_nonneg hr.le _) (norm_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (component_le A i q p) hd)
  unfold term dual
  rw [norm_mul, Real.rpow_neg hr.le, Real.rpow_natCast,
    mul_mul_mul_comm, mul_inv_cancel₀ (pow_ne_zero q hr.ne'), one_mul]

/-- Formula (7) for α = 0, on a finite set of arbitrary pairs. -/
theorem finite_bound (A : Coeff a b) (q : ℕ) (hq : a + b < 2 * q)
    (x : Residual (a + b)) (i : Fin (a + b)) (S : Finset (PairIndex a b)) :
    ∑ p ∈ S, ‖term a b A x i p‖ ≤
      Real.sqrt (∑ p ∈ S, levelTerm A q p) * Real.sqrt (loss (a + b) q) := by
  have hs := dual_square a b q hq x
  have hd : ∑ p ∈ S, dual a b q x p ^ 2 ≤ loss (a + b) q :=
    (hs.summable.sum_le_tsum S (fun p _ => sq_nonneg _)).trans_eq hs.tsum_eq
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S
    (fun p => Real.sqrt (levelTerm A q p)) (dual a b q x)
  simp only [fun p => Real.sq_sqrt (level_nonneg A q p)] at hcs
  exact (Finset.sum_le_sum (fun p _ => term_le A x i q p)).trans
    (hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (Real.sqrt_nonneg _)))

theorem absolute (A : Coeff a b) (q : ℕ) (hq : a + b < 2 * q)
    (h : Summable (levelTerm A q)) (x : Residual (a + b)) (i : Fin (a + b)) :
    Summable (fun p => ‖term a b A x i p‖) := by
  apply summable_of_sum_le (f := fun p => ‖term a b A x i p‖)
    (c := Real.sqrt (∑' p, levelTerm A q p) *
    Real.sqrt (loss (a + b) q)) (fun _ => norm_nonneg _)
  intro S
  exact (finite_bound A q hq x i S).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (h.sum_le_tsum S (fun p _ => level_nonneg A q p)))
    (Real.sqrt_nonneg _))

/-- The selected finite set works simultaneously for every x and every component. -/
theorem uniform_tails (A : Coeff a b) (q : ℕ) (hq : a + b < 2 * q)
    (h : Summable (levelTerm A q)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset (PairIndex a b), ∀ T : Finset (PairIndex a b), Disjoint S T →
      ∀ (x : Residual (a + b)) (i : Fin (a + b)), ∑ p ∈ T, ‖term a b A x i p‖ < ε := by
  classical
  let D := ∑' p, levelTerm A q p
  have ht : Tendsto (fun S : Finset (PairIndex a b) =>
      Real.sqrt (D - ∑ p ∈ S, levelTerm A q p) * Real.sqrt (loss (a + b) q)) atTop (𝓝 0) := by
    have hh : Tendsto (fun S : Finset (PairIndex a b) => ∑ p ∈ S, levelTerm A q p)
        atTop (𝓝 D) := h.hasSum
    simpa only [sub_self, Real.sqrt_zero, zero_mul] using
      ((tendsto_const_nhds (x := D)).sub hh).sqrt.mul_const (Real.sqrt (loss (a + b) q))
  obtain ⟨S,hS⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨S, fun T hST x i => ?_⟩
  have hT : (∑ p ∈ T, levelTerm A q p) ≤ D - ∑ p ∈ S, levelTerm A q p := by
    rw [le_sub_iff_add_le, add_comm, ← Finset.sum_union hST]
    exact h.sum_le_tsum _ (fun p _ => level_nonneg A q p)
  exact lt_of_le_of_lt ((finite_bound A q hq x i T).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hT) (Real.sqrt_nonneg _))) hS

/-- The strip integral of every real field satisfies the involution in (R2). -/
theorem analysis_reality (a b : ℕ) (u : Lift a b) : Hermitian (analysis a b u) :=
  analysis_hermitian a b (strip a b) u

theorem analysis_mean (a b : ℕ) (u : Lift a b) (hu : PhysicalCore a b u) :
    b = 0 → ∀ i, analysis a b u i 0 0 = 0 := by
  rintro rfl i
  refine (periodic_zero a (strip a 0) u i).trans ?_
  rw [integral_complex_ofReal]
  exact (congrArg Complex.ofReal (hu.2.2.2.2 rfl i)).trans Complex.ofReal_zero

/-- Existence and uniqueness of a real periodic representative use only (R1)
and (R2). Derivative estimates and recovery of the original array are separate. -/
theorem representative (A : Coeff a b) (hl : AllLevels A) (hr : Hermitian A) :
    ∃! u : Lift a b, Represents a b A u ∧
      ∀ x (j : Fin a), u (x + Pi.single (Fin.castAdd b j) 1) = u x := by
  let q := (a + b) / 2 + 1
  have hq : a + b < 2 * q := by unfold q; omega
  obtain ⟨u, hu, hp⟩ := exists_real_periodic A hr
    (fun x i => (absolute A q hq (hl q) x i).of_norm)
  exact ⟨u, ⟨hu, hp⟩, fun _ hv => representative_unique A hv.1 hu⟩

end EmporerAllDimensions.MixedSynthesis
end
