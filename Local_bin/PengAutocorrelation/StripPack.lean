import AreaDesign
import Quantile
import SlicePack
import Strips

/-!
# Packing a strip cut by quantiles

Regroup each source-cell pair and target-cell pair into two individual
quantile pieces. Their target endpoints agree with the affine maps, so
the pointwise two-bin estimate applies. Integration over one unit of the
source sum gives the bound required by the transport design.
-/

noncomputable section

namespace Peng.Ramps

open Finset MeasureTheory

variable {N M : ℕ} {g p : ℕ → ℝ}

/-- Group the four indices by coordinate instead of by grid. -/
private theorem regroup (N M : ℕ) (f : Pair → Pair → ℝ) :
    (∑ j ∈ cells N, ∑ i ∈ cells M, f j i) =
      ∑ q ∈ range N ×ˢ range M, ∑ r ∈ range N ×ˢ range M,
        f (q.1,r.1) (q.2,r.2) := by
  simp only [cells, sum_product]
  exact sum_congr rfl fun _ _ => sum_comm

/-- Both signs of the separation fit in two unit bins on each slice. -/
theorem width_packed (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i)
    (n : ℕ) (s : ℝ) :
    (∑ j ∈ cells N, ∑ i ∈ cells M,
      (slope g p j.1 i.1 + slope g p j.2 i.2) * width g p j i n s) ≤ 2 := by
  let P := range N ×ˢ range M
  let lo := fun q : Pair => X g p q.1 q.2
  let hi := fun q : Pair => X g p q.1 (q.2+1)
  let A := fun q : Pair => slope g p q.1 q.2
  let U := fun q : Pair => quantileOffset g p q.1 q.2
  have limits {q : Pair} (hq : q ∈ P) : q.1 < N ∧ q.2 < M :=
    ⟨mem_range.mp (mem_product.mp hq).1, mem_range.mp (mem_product.mp hq).2⟩
  have hA (q : Pair) (hq : q ∈ P) : 0 < A q :=
    div_pos (hg _ (limits hq).1) (hp _ (limits hq).2)
  have hx (q : Pair) (hq : q ∈ P) : lo q ≤ hi q :=
    X_mono (hg _ (limits hq).1) hp (Nat.le_succ _) (limits hq).2
  have ho : SlicePack.Ordered P lo hi A U := by
    intro q hq hne r hr hne' hqr
    obtain ⟨hq₁,hq₂⟩ := limits hq
    obtain ⟨hr₁,hr₂⟩ := limits hr
    have eq := quantile_affine (hg _ hq₁) (hp _ hq₂)
    have er := quantile_affine (hg _ hr₁) (hp _ hr₂)
    simp only [lo, hi, A, U, slope, eq.1, eq.2, er.1, er.2]
    exact quantile_disjoint hg hp hq₁ hr₁ hq₂ hr₂ hne hne' hqr
  rw [regroup]
  exact pieceSlice_packing_signed P lo hi A U hA hx ho n s

/-- The packing inequality of the finite transport design. -/
theorem strips_packed (hg : ∀ j < N, 0 < g j) (hp : ∀ i < M, 0 < p i) :
    ∀ k ∈ range (2*N), ∀ n ∈ range M,
      (∑ j ∈ cells N, ∑ i ∈ cells M,
        (slope g p j.1 i.1 + slope g p j.2 i.2) * strips g p k j i n) ≤ 2 := by
  intro k _ n _
  let f := fun (j i : Pair) (s : ℝ) =>
    (slope g p j.1 i.1 + slope g p j.2 i.2) * width g p j i n s
  have hc (j i : Pair) : Continuous (f j i) :=
    continuous_const.mul (width_ct g p j i n)
  have hs : Continuous (fun s => ∑ j ∈ cells N, ∑ i ∈ cells M, f j i s) :=
    continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => hc j i
  calc
    _ = ∑ j ∈ cells N, ∑ i ∈ cells M, ∫ s in (k : ℝ)..(k : ℝ)+1, f j i s := by
      refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
      unfold f strips
      rw [intervalIntegral.integral_const_mul]
    _ = ∫ s in (k : ℝ)..(k : ℝ)+1, ∑ j ∈ cells N, ∑ i ∈ cells M, f j i s :=
      combine _ _ f hc _ _
    _ ≤ ∫ _s in (k : ℝ)..(k : ℝ)+1, (2 : ℝ) :=
      intervalIntegral.integral_mono_on (by linarith)
        (hs.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun s _ => width_packed hg hp n s)
    _ = 2 := by simp

end Peng.Ramps
