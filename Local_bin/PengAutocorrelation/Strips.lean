import AreaDesign
import Quantile
import Bin

/-! Pair the two signed bins and integrate the resulting slice in each strip. -/
noncomputable section
namespace Peng.Ramps
open Finset MeasureTheory

def line (g p : ℕ → ℝ) (j i : Pair) (r : ℝ) :=
  slice (slope g p j.1 i.1) (slope g p j.2 i.2)
    (quantileOffset g p j.1 i.1) (quantileOffset g p j.2 i.2) r
    (X g p j.1 i.1) (X g p j.1 (i.1+1)) (X g p j.2 i.2) (X g p j.2 (i.2+1))

def width (g p : ℕ → ℝ) (j i : Pair) (n : ℕ) (s : ℝ) :=
  line g p j i n s + line g p j i (-(n:ℝ)-1) s

def strips (g p : ℕ → ℝ) : Area :=
  fun k j i n => ∫ s in (k:ℝ)..(k:ℝ)+1, width g p j i n s

theorem line_ct (g p : ℕ → ℝ) (j i : Pair) (r : ℝ) :
    Continuous (line g p j i r) := slice_continuous _ _ _ _ _ _ _ _ _

theorem width_ct (g p : ℕ → ℝ) (j i : Pair) (n : ℕ) :
    Continuous (width g p j i n) := (line_ct ..).add (line_ct ..)

lemma strips_nn (g p : ℕ → ℝ) (k : ℕ) (j i : Pair) (n : ℕ) :
    0 ≤ strips g p k j i n := by
  apply intervalIntegral.integral_nonneg (by linarith)
  intro s _
  exact add_nonneg (le_max_left _ _) (le_max_left _ _)

lemma combine {ι κ : Type*} (P : Finset ι) (Q : Finset κ)
    (f : ι → κ → ℝ → ℝ) (hf : ∀ i j, Continuous (f i j)) (a b : ℝ) :
    (∑ i ∈ P, ∑ j ∈ Q, ∫ s in a..b, f i j s) =
      ∫ s in a..b, ∑ i ∈ P, ∑ j ∈ Q, f i j s := by
  rw [intervalIntegral.integral_finsetSum (f := fun i s => ∑ j ∈ Q, f i j s)
    (fun i _ => (continuous_finsetSum _ (fun j _ => hf i j)).intervalIntegrable _ _)]
  exact sum_congr rfl fun i _ =>
    (intervalIntegral.integral_finsetSum (f := f i)
      (fun j _ => (hf i j).intervalIntegrable _ _)).symm

lemma strips_join (g p : ℕ → ℝ) (N : ℕ) (j i : Pair) (n : ℕ) :
    (∑ k ∈ range (2*N), strips g p k j i n) =
    (∫ s in (0:ℝ)..(↑(2*N:ℕ):ℝ), line g p j i n s) +
    (∫ s in (0:ℝ)..(↑(2*N:ℕ):ℝ), line g p j i (-(n:ℝ)-1) s) := by
  have hh := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k:ℝ)) (n := 2*N) (μ := volume)
    (f := width g p j i n) (fun _ _ => (width_ct ..).intervalIntegrable _ _)
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero] at hh
  unfold strips
  rw [hh]
  exact intervalIntegral.integral_add ((line_ct ..).intervalIntegrable _ _)
    ((line_ct ..).intervalIntegrable _ _)

variable {g p : ℕ → ℝ} {M N : ℕ}

lemma line_integral (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i)
    {j i : Pair} (hj : j ∈ cells N) (hi : i ∈ cells M) (r : ℝ) :
    slope g p j.1 i.1 * slope g p j.2 i.2 *
      (∫ s in (0:ℝ)..(↑(2*N:ℕ):ℝ), line g p j i r s) =
    corners (binKernel r)
      (Y g p i.1 j.1) (Y g p i.1 (j.1+1)) (Y g p i.2 j.2) (Y g p i.2 (j.2+1)) := by
  have hj1 := mem_range.mp (mem_product.mp hj).1
  have hj2 := mem_range.mp (mem_product.mp hj).2
  have hi1 := mem_range.mp (mem_product.mp hi).1
  have hi2 := mem_range.mp (mem_product.mp hi).2
  have hlo : 0 ≤ X g p j.1 i.1 + X g p j.2 i.2 :=
    add_nonneg ((Nat.cast_nonneg _).trans (X_bounds ..).1) ((Nat.cast_nonneg _).trans (X_bounds ..).1)
  have hhi : X g p j.1 (i.1+1) + X g p j.2 (i.2+1) ≤ (↑(2*N:ℕ):ℝ) := by
    refine (add_le_add (X_bounds ..).2 (X_bounds ..).2).trans ?_
    exact_mod_cast (by omega : j.1+1+(j.2+1) ≤ 2*N)
  have h1 := quantile_affine (hg _ hj1) (hp _ hi1)
  have h2 := quantile_affine (hg _ hj2) (hp _ hi2)
  unfold line slope
  rw [integral_bin_transport (div_pos (hg _ hj1) (hp _ hi1)) (div_pos (hg _ hj2) (hp _ hi2))
    (X_mono (hg _ hj1) hp (Nat.le_succ _) hi1)
    (X_mono (hg _ hj2) hp (Nat.le_succ _) hi2) hlo hhi,
    h1.1,h1.2,h2.1,h2.2]

end Peng.Ramps
