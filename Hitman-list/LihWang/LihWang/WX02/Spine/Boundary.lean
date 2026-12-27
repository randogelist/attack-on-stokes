import LihWang.WX02.Spine.Matching
import LihWang.WX02.Spine.Radial
import Mathlib.Topology.Order.Basic

/-!
§43.3. Extend the half-chord along the segment from J to A.
Only the permanent polynomial is passed to the limit. The extraction
tilts and the stage certificates can vary freely on the open segment.
-/

noncomputable section
namespace LihWang.WX02

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

def Positive (A : Matrix (Fin n) (Fin n) ℝ) : Prop := ∀ i j, 0 < A i j

theorem endpoint_pos {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hp : Positive A) : 0 < profile A 1 := by
  rw [profile_one]
  refine div_pos ?_ (d_pos n hn)
  unfold Matrix.permanent
  refine Finset.sum_pos (fun σ _ => ?_) Finset.univ_nonempty
  exact Finset.prod_pos (fun i _ => hp (σ i) i)

/-- The regularization parameter is ε = 1 − s. -/
def blend (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 - s) • J n + s • A

theorem blend_sub (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) (i j : Fin n) :
    blend A s i j - J n i j = s * (A i j - J n i j) := by
  simp only [blend, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- All active entries, and hence both active row and active column
sets, are unchanged as long as s is nonzero. -/
theorem blend_uniform_iff (A : Matrix (Fin n) (Fin n) ℝ) {s : ℝ}
    (hs : s ≠ 0) (i j : Fin n) :
    blend A s i j = J n i j ↔ A i j = J n i j := by
  rw [← sub_eq_zero, blend_sub, mul_eq_zero, or_iff_right hs, sub_eq_zero]

theorem variance_blend (A : Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    variance (blend A s) = s ^ 2 * variance A := by
  unfold variance
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  change (blend A s i j - J n i j) ^ 2 = s ^ 2 * (A i j - J n i j) ^ 2
  rw [blend_sub, mul_pow]

theorem blend_positive (hn : 1 ≤ n) (hA : DS A) {s : ℝ}
    (hs : 0 ≤ s) (hu : s < 1) : Positive (blend A s) := by
  intro i j
  have hJ : 0 < J n i j := by
    change (0 : ℝ) < 1 / (n : ℝ)
    exact div_pos zero_lt_one (Nat.cast_pos.mpr hn)
  simp only [blend, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hu) hJ) (mul_nonneg hs (hA.1 i j))

theorem blend_ds (hn : 1 ≤ n) (hA : DS A) {s : ℝ}
    (hs : 0 ≤ s) (hu : s < 1) : DS (blend A s) := by
  have hne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hone : (∑ _i : Fin n, (1 : ℝ) / n) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
      one_div, mul_inv_cancel₀ hne]
  refine ⟨fun i j => (blend_positive hn hA hs hu i j).le, ?_, ?_⟩
  · intro i
    have hr : (∑ j, J n i j) = 1 := hone
    simp only [blend, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hr, hA.2.1 i, mul_one, sub_add_cancel]
  · intro j
    have hc : (∑ i, J n i j) = 1 := hone
    simp only [blend, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hc, hA.2.2 j, mul_one, sub_add_cancel]

theorem profile_interior_pos (hn : 1 ≤ n) (hA : DS A) {s : ℝ}
    (hs : 0 ≤ s) (hu : s < 1) : 0 < profile A s := by
  have h := endpoint_pos hn (blend_positive hn hA hs hu)
  rw [profile_one] at h
  exact h

theorem line_blend (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    line (blend A s) t = line A (s * t) := by
  have he : (1 - t) • J n + t • blend A s = (1 - s * t) • J n + (s * t) • A := by
    ext i j
    simp only [blend, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  unfold line
  rw [he]

/-- It suffices to prove the chord on any open tail of the same ray.
There is no need to extend an auxiliary logarithm to the boundary. -/
theorem halfChord_of_blends {a : ℝ} (ha : a < 1)
    (h : ∀ s : ℝ, a < s → s < 1 → HalfChord (blend A s)) : HalfChord A := by
  intro t ht hu
  have hc : Continuous (line A) :=
    continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_line A x).continuousAt)
  have hmul : Continuous (fun s : ℝ => s * t) := continuous_id.mul continuous_const
  have hrhs : Continuous (fun s : ℝ => (1 - t) * d n + t * line A s) :=
    continuous_const.add (continuous_const.mul hc)
  let C := {s : ℝ | line A (s * t) ≤ (1 - t) * d n + t * line A s}
  have hclosed : IsClosed C := isClosed_le (hc.comp hmul) hrhs
  have hsub : Set.Ioo a 1 ⊆ C := by
    intro s hs
    have hst := h s hs.1 hs.2 t ht hu
    rw [line_blend] at hst
    exact hst
  have hm : (1 : ℝ) ∈ closure (Set.Ioo a 1) := by
    rw [closure_Ioo ha.ne]
    exact ⟨ha.le, le_rfl⟩
  have hend : (1 : ℝ) ∈ C := closure_minimal hsub hclosed hm
  change line A (1 * t) ≤ (1 - t) * d n + t * line A 1 at hend
  rwa [one_mul, line_one] at hend

theorem halfChord_of_positive_blends (hn : 1 ≤ n) (hA : DS A)
    (h : ∀ s : ℝ, 0 < s → s < 1 → DS (blend A s) → Positive (blend A s) →
      HalfChord (blend A s)) : HalfChord A := by
  apply halfChord_of_blends (zero_lt_one : (0 : ℝ) < 1)
  intro s hs hu
  exact h s hs hu (blend_ds hn hA hs.le hu) (blend_positive hn hA hs.le hu)

theorem halfChord_of_positive {n : ℕ} (hn : 1 ≤ n) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : DS A)
    (h : ∀ B : Matrix (Fin n) (Fin n) ℝ, DS B → Positive B → HalfChord B) :
    HalfChord A :=
  halfChord_of_positive_blends hn hA (fun s _ _ => h (blend A s))

end LihWang.WX02
end
