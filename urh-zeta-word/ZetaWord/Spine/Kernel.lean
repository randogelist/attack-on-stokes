import Mathlib

/-! Quadratic positivity for all finite leading blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace URHConditional.ZetaWord

open Filter
open scoped Topology

def Positive (K : ℕ → ℕ → ℝ) : Prop :=
  ∀ (m : ℕ) (v : Fin m → ℝ), 0 ≤
    ∑ i : Fin m, ∑ j : Fin m, v i * K i.val j.val * v j

def pick (f : ℕ → ℝ) (i j : ℕ) : ℝ :=
  (f i + f j) / (11 + (i : ℝ) + (j : ℝ))

theorem outer_positive (f : ℕ → ℝ) : Positive (fun i j => f i * f j) := by
  intro m v
  have he : (∑ i : Fin m, ∑ j : Fin m, v i * (f i.val * f j.val) * v j) =
      (∑ i : Fin m, v i * f i.val)^2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    ring
  rw [he]
  exact sq_nonneg _

variable {K L : ℕ → ℕ → ℝ}

theorem Positive.plus (h : Positive K) (g : Positive L) :
    Positive (fun i j => K i j + L i j) := by
  intro m v
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  exact add_nonneg (h m v) (g m v)

theorem Positive.scale (h : Positive K) (c : ℝ) (hc : 0 ≤ c) :
    Positive (fun i j => c * K i j) := by
  intro m v
  refine le_trans (mul_nonneg hc (h m v)) (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

theorem Positive.diagonal (h : Positive K) (f : ℕ → ℝ) :
    Positive (fun i j => f i * f j * K i j) := by
  intro m v
  refine le_trans (h m (fun i => v i * f i.val)) (le_of_eq ?_)
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  ring

theorem positive_limit {α : Type*} {l : Filter α} [l.NeBot]
    (A : α → ℕ → ℕ → ℝ) (h : ∀ t, Positive (A t))
    (lim : ∀ i j, Tendsto (fun t => A t i j) l (𝓝 (K i j))) :
    Positive K := by
  intro m v
  have hl : Tendsto (fun t => ∑ i : Fin m, ∑ j : Fin m,
      v i * A t i.val j.val * v j) l
      (𝓝 (∑ i : Fin m, ∑ j : Fin m, v i * K i.val j.val * v j)) := by
    refine tendsto_finsetSum (f := fun i : Fin m => fun t =>
      ∑ j : Fin m, v i * A t i.val j.val * v j) Finset.univ ?_
    intro i _
    refine tendsto_finsetSum (f := fun j : Fin m => fun t =>
      v i * A t i.val j.val * v j) Finset.univ ?_
    intro j _
    exact ((lim i.val j.val).const_mul (v i)).mul_const (v j)
  exact ge_of_tendsto hl (Eventually.of_forall fun t => h t m v)

theorem positive_series {α : Type*}
    (A : α → ℕ → ℕ → ℝ) (h : ∀ t, Positive (A t))
    (hs : ∀ i j, HasSum (fun t => A t i j) (K i j)) : Positive K := by
  classical
  refine positive_limit (l := (atTop : Filter (Finset α)))
    (fun s i j => ∑ t ∈ s, A t i j) ?_ (fun i j => hs i j)
  intro s
  induction s using Finset.induction_on with
  | empty => intro m v; simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a).plus ih

theorem pick_add {f g : ℕ → ℝ}
    (hf : Positive (pick f)) (hg : Positive (pick g)) :
    Positive (pick (fun i => f i + g i)) := by
  have he : pick (fun i => f i + g i) = fun i j => pick f i j + pick g i j := by
    funext i j
    unfold pick
    ring
  rw [he]
  exact hf.plus hg

theorem pick_scale {f : ℕ → ℝ} (hf : Positive (pick f)) (c : ℝ) (hc : 0 ≤ c) :
    Positive (pick (fun i => c * f i)) := by
  have he : pick (fun i => c * f i) = fun i j => c * pick f i j := by
    funext i j
    unfold pick
    ring
  rw [he]
  exact hf.scale c hc

def width (i : ℕ) : ℝ := 11 / 2 + (i : ℝ)

theorem width_pos (i : ℕ) : 0 < width i := by unfold width; positivity

theorem width_sum (i j : ℕ) :
    11 + (i : ℝ) + (j : ℝ) = width i + width j := by unfold width; ring

def cauchy (i j : ℕ) : ℝ := 1 / (11 + (i : ℝ) + (j : ℝ))

/-- The Cayley expansion of 1/(a+b) is a sum of real outer products. -/
theorem cauchy_positive : Positive cauchy := by
  let q (i : ℕ) := (width i - 1) / (width i + 1)
  let u (k i : ℕ) := q i ^ k / (width i + 1)
  have hlo (i : ℕ) : 0 ≤ q i := by
    have hw : 1 ≤ width i := by unfold width; linarith [Nat.cast_nonneg (α := ℝ) i]
    exact div_nonneg (sub_nonneg.mpr hw) (add_nonneg (width_pos i).le zero_le_one)
  have hhi (i : ℕ) : q i < 1 := by
    have hw := width_pos i
    exact (div_lt_one (by linarith : 0 < width i + 1)).mpr (by linarith)
  refine positive_series (fun k i j => 2 * (u k i * u k j))
    (fun k => (outer_positive (u k)).scale 2 (by norm_num)) ?_
  intro i j
  have hq : q i * q j < 1 := by
    calc
      _ ≤ q i * 1 := mul_le_mul_of_nonneg_left (hhi j).le (hlo i)
      _ < 1 := by simpa using hhi i
  have hi := width_pos i
  have hj := width_pos j
  have he : 1 - q i * q j =
      2 * (width i + width j) / ((width i + 1) * (width j + 1)) := by
    dsimp [q]
    field_simp <;> ring
  have hs := (hasSum_geometric_of_lt_one (mul_nonneg (hlo i) (hlo j)) hq).mul_left
    (2 / ((width i + 1) * (width j + 1)))
  have ht : 2 / ((width i + 1) * (width j + 1)) * (1 - q i * q j)⁻¹ = cauchy i j := by
    rw [he, cauchy, width_sum]
    field_simp <;> ring
  rw [← ht]
  refine hs.congr_fun fun k => ?_
  dsimp only [u]
  rw [mul_pow]
  field_simp <;> ring

theorem pick_const (c : ℝ) (hc : 0 ≤ c) : Positive (pick (fun _ => c)) := by
  have he : pick (fun _ => c) = fun i j => (2 * c) * cauchy i j := by
    funext i j
    unfold pick cauchy
    ring
  rw [he]
  exact cauchy_positive.scale _ (by positivity)

end URHConditional.ZetaWord
end
