import CollatzDeltaOne.Spine.Cut
import CollatzDeltaOne.Spine.Telescope

/-! Positive-integer inverse operators, with a linear restriction on
the number of odd moves counted from the target outwards. -/
namespace CollatzDeltaOne.Single.Prefix.Spine.Paths
open CollatzAP Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def fiber (t y : ℕ) :=
  (Icc 1 (y * 2^t)).filter fun n => orbit t n = y

def op (t : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑ n ∈ fiber t y, Inverse.factor t n * f n

def W (t : ℕ) := op t (fun _ => 1)

def avg (q : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ y ∈ Icc 1 (3^q), f y) / (3:ℝ)^q

def Per (q : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → f (n + 3^q) = f n

def Good (t n : ℕ) : Prop :=
  ∀ j ≤ t, 5 * Inverse.odds j (orbit (t-j) n) ≤ 3*j

def K (t : ℕ) (f : ℕ → ℝ) (y : ℕ) : ℝ :=
  ∑ n ∈ (fiber t y).filter (Good t), Inverse.factor t n * f n

def Bad (l t n : ℕ) : Prop :=
  ∃ j ≤ t, l ≤ j ∧ 3*j < 5 * Inverse.odds j (orbit (t-j) n)

def loss (l t : ℕ) := op t (fun n => if Bad l t n then 1 else 0)

def rate : ℝ := ((7/6:ℝ)^2 + (6/7:ℝ)^3)/2

theorem mem_fiber {t n y : ℕ} : n ∈ fiber t y ↔ 0 < n ∧ orbit t n = y := by
  rw [fiber, mem_filter, mem_Icc]
  constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  rintro ⟨hn,rfl⟩
  refine ⟨⟨hn, ?_⟩, rfl⟩
  calc
    n = 1 * n := (one_mul _).symm
    _ ≤ 3 ^ Inverse.odds t n * n := Nat.mul_le_mul_right _ (show 0 < 3 ^ Inverse.odds t n by positivity)
    _ ≤ 2 ^ t * orbit t n := Inverse.affine_le t n
    _ = _ := Nat.mul_comm _ _

theorem fiber_eq {t n y : ℕ} (h : n ∈ fiber t y) : orbit t n = y :=
  (mem_fiber.mp h).2

theorem op_zero (f : ℕ → ℝ) {y : ℕ} (hy : 0 < y) : op 0 f y = f y := by
  have he : fiber 0 y = {y} := by
    ext n
    rw [mem_fiber, orbit_zero, mem_singleton]
    exact ⟨fun h => h.2, fun e => ⟨e.symm ▸ hy, e⟩⟩
  simp [op,he,Inverse.factor,Inverse.odds]

theorem op_one (f : ℕ → ℝ) {y : ℕ} (hy : 0 < y) :
    op 1 f y = (f (2*y) + if y%3=2 then 3 * f ((2*y-1)/3) else 0) / 2 := by
  have he : fiber 1 y = Inverse.children y := by
    ext n
    rw [mem_fiber, Inverse.mem_children_iff]
    change (0 < n ∧ H n = y) ↔ H n = y
    exact ⟨fun h => h.2, fun h => ⟨by unfold H at h; split at h <;> omega, h⟩⟩
  have h0 : Inverse.factor 1 (2*y) = 1/2 := by
    norm_num [Inverse.factor,Inverse.odds,Nat.mul_mod]
  unfold op
  rw [he, Inverse.children]
  by_cases h : y % 3 = 2
  · have hne : (2*y-1)/3 ∉ ({2*y} : Finset ℕ) := by
      rw [mem_singleton]
      omega
    have h1 : Inverse.factor 1 ((2*y-1)/3) = 3/2 := by
      have hh : ((2*y-1)/3)%2 = 1 := by omega
      norm_num [Inverse.factor,Inverse.odds,hh]
    rw [if_pos h, if_pos h, sum_insert hne, sum_singleton, h0, h1]
    ring
  · rw [if_neg h, if_neg h, sum_singleton, h0]
    ring

theorem W_one {y : ℕ} (hy : 0 < y) :
    W 1 y = ((if y % 3 = 2 then 3 else 0) + 1 : ℝ) / 2 := by
  rw [W,op_one _ hy]
  by_cases h : y % 3 = 2 <;> norm_num [h]

theorem fiber_add (s t y : ℕ) :
    fiber (s+t) y = (fiber s y).biUnion (fiber t) := by
  ext n
  rw [mem_fiber, orbit_add, mem_biUnion]
  constructor
  · rintro ⟨hn,he⟩
    exact ⟨orbit t n, mem_fiber.mpr ⟨CollatzDensity.orbit_positive t n hn,he⟩,
      mem_fiber.mpr ⟨hn,rfl⟩⟩
  rintro ⟨z,hz,hn⟩
  rw [fiber_eq hn]
  exact ⟨(mem_fiber.mp hn).1, fiber_eq hz⟩

theorem fiber_disjoint (s t y : ℕ) :
    Set.PairwiseDisjoint (↑(fiber s y) : Set ℕ) (fiber t) := by
  intro x _ z _ h
  apply Finset.disjoint_left.mpr
  intro n hx hz
  exact h ((fiber_eq hx).symm.trans (fiber_eq hz))

theorem op_add (s t : ℕ) (f : ℕ → ℝ) : op (s+t) f = op s (op t f) := by
  funext y
  unfold op
  rw [fiber_add, sum_biUnion (fiber_disjoint s t y)]
  refine sum_congr rfl ?_
  intro z _
  rw [mul_sum]
  refine sum_congr rfl ?_
  intro n hn
  rw [Inverse.factor_cut, fiber_eq hn, mul_assoc]

theorem op_nonneg (t : ℕ) {f : ℕ → ℝ} (hf : ∀ n, 0 < n → 0 ≤ f n)
    (y : ℕ) : 0 ≤ op t f y :=
  sum_nonneg fun n h => mul_nonneg (Inverse.factor_nonneg t n) (hf n (mem_fiber.mp h).1)

theorem K_le (t y : ℕ) : K t (fun _ => 1) y ≤ W t y :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun n _ _ =>
    mul_nonneg (Inverse.factor_nonneg t n) zero_le_one

theorem W_at_four (t : ℕ) : W t 4 = Inverse.weight t := by
  simp only [W, op, fiber, Inverse.weight, Inverse.layer, Inverse.factor, mul_one]

end
end CollatzDeltaOne.Single.Prefix.Spine.Paths
