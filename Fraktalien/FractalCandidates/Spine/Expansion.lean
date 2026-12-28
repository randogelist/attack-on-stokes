import FractalCandidates.Spine.Basic

/-! Digit expansions with a moving starting index. -/
noncomputable section
open Filter Set Topology
namespace FractalCandidates

variable {q : ℕ}

def series (d : Fin q → ℝ) (n : ℕ) (a : ℕ → Fin q) : ℝ :=
  ∑' i, w (i+n) * d (a i)

def shift {α : Type} (a : ℕ → α) : ℕ → α := fun i => a (i+1)

theorem series_summable (hs : ScaleSpec) (d : Fin q → ℝ) (n : ℕ) (a : ℕ → Fin q) :
    Summable (fun i => w (i+n) * d (a i)) := by
  let B := ∑ i, ‖d i‖
  refine Summable.of_norm_bounded ((hs.tail n).summable.mul_right B) ?_
  intro i
  rw [norm_mul, Real.norm_of_nonneg (hs.wpos _).le]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => ‖d j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (a i))) (hs.wpos _).le

theorem series_step (hs : ScaleSpec) (d : Fin q → ℝ) (n : ℕ) (a : ℕ → Fin q) :
    series d n a = w n * d (a 0) + series d (n+1) (shift a) := by
  unfold series
  rw [(series_summable hs d n a).tsum_eq_zero_add]
  rw [zero_add]
  congr 1
  apply tsum_congr
  intro i
  simp only [shift, show i+1+n = i+(n+1) by omega]

theorem series_continuous (hs : ScaleSpec) (d : Fin q → ℝ) (n : ℕ) :
    Continuous (series d n) := by
  let B := ∑ i, ‖d i‖
  unfold series
  have hd : Continuous d := continuous_of_discreteTopology
  refine continuous_tsum (f := fun i (a : ℕ → Fin q) => w (i+n) * d (a i))
    (fun i => continuous_const.mul (hd.comp (continuous_apply i)))
    ((hs.tail n).summable.mul_right B) ?_
  intro i a
  rw [norm_mul, Real.norm_of_nonneg (hs.wpos _).le]
  exact mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => ‖d j‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (a i))) (hs.wpos _).le

theorem series_bounds (hs : ScaleSpec) {d : Fin q → ℝ} {l r : ℝ}
    (hd : ∀ i, d i ∈ Icc l r) (n : ℕ) (a : ℕ → Fin q) :
    series d n a ∈ Icc (S n * l) (S n * r) := by
  have hh := (series_summable hs d n a).hasSum
  constructor
  · exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (hd (a i)).1 (hs.wpos _).le)
      ((hs.tail n).mul_right l) hh
  · exact hasSum_le (fun i => mul_le_mul_of_nonneg_left (hd (a i)).2 (hs.wpos _).le)
      hh ((hs.tail n).mul_right r)

/-- A geometric remainder bound turns a one-step covering lemma into
an infinite digit expansion. The set of admissible residuals may shrink. -/
theorem realize (hs : ScaleSpec) {d : Fin q → ℝ} {N : ℕ} (T : ℕ → Set ℝ)
    (B : ℝ) (bound : ∀ n, N ≤ n → ∀ x ∈ T n, |x| ≤ S n * B)
    (step : ∀ n, N ≤ n → ∀ x ∈ T n, ∃ i, x - w n * d i ∈ T (n+1))
    {x : ℝ} (hx : x ∈ T N) : x ∈ range (series d N) := by
  classical
  let X (i : ℕ) := ↥(T (i+N))
  have pick (i : ℕ) (y : X i) : ∃ j, (y : ℝ) - w (i+N) * d j ∈ T (i+1+N) := by
    rw [show i+1+N = i+N+1 by omega]
    exact step (i+N) (by omega) y.val y.property
  let nextR (i : ℕ) (y : X i) : X (i+1) := ⟨_, (pick i y).choose_spec⟩
  let z : ∀ i, X i := Nat.rec (motive := X) ⟨x, by simpa using hx⟩ nextR
  let a (i : ℕ) := (pick i (z i)).choose
  have hz (i : ℕ) : (z (i+1)).val = (z i).val - w (i+N) * d (a i) := rfl
  have tel (m : ℕ) : (∑ i ∈ Finset.range m, w (i+N) * d (a i)) = x - (z m).val := by
    induction m with
    | zero => rw [Finset.range_zero, Finset.sum_empty, show (z 0).val = x from rfl, sub_self]
    | succ m ih => rw [Finset.sum_range_succ, ih, hz]; ring
  have ht : Tendsto (fun m => (z m).val) atTop (𝓝 0) := by
    have hu : Tendsto (fun m => S (m+N) * B) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul] using
        (hs.vanishes.comp (tendsto_add_atTop_nat N)).mul_const B
    refine squeeze_zero_norm (fun m => ?_) hu
    rw [Real.norm_eq_abs]
    exact bound (m+N) (by omega) (z m).val (z m).property
  refine ⟨a, ?_⟩
  unfold series
  apply HasSum.tsum_eq
  apply (Summable.hasSum_iff_tendsto_nat (series_summable hs d N a)).2
  simp_rw [tel]
  simpa only [sub_zero] using (tendsto_const_nhds (x := x)).sub ht

/-- Cover a line segment by successive overlapping children. -/
theorem chain_cover {α : Type} {x : ℝ} {P : α → ℝ} {i j : α}
    {l r : ℝ} (hi : P i + l ≤ x) (hj : x ≤ P j + r)
    (c : List α) (hc : List.IsChain (fun a b => P b + l ≤ P a + r) (i :: c ++ [j])) :
    ∃ a, x - P a ∈ Icc l r := by
  induction c generalizing i with
  | nil =>
    have hh : P j + l ≤ P i + r := (List.isChain_cons_cons.mp hc).1
    by_cases h : x ≤ P i + r
    · exact ⟨i, by constructor <;> linarith⟩
    · exact ⟨j, by constructor <;> linarith⟩
  | cons a c ih =>
    obtain ⟨ha, hb⟩ := List.isChain_cons_cons.mp hc
    by_cases h : x ≤ P i + r
    · exact ⟨i, by constructor <;> linarith⟩
    · exact ih (i := a) (by change P a + l ≤ P i + r at ha; linarith) hb

end FractalCandidates

end
