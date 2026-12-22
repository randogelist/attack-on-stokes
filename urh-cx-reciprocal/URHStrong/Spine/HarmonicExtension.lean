import URHStrong.Spine.Analytics

/-!
The bias at the real nodes has an explicit holomorphic extension.
After division by the coordinate its defining series is bounded uniformly
by the shifted p-series with exponent two. Integer values follow from a
telescoping difference of adjacent samples.
-/
set_option autoImplicit false
noncomputable section

namespace URHStrong
namespace HarmonicSeries
open Filter Finset
open scoped Topology

def term (n : ℕ) (s : ℂ) : ℂ :=
  1 / (((n+1 : ℕ) : ℂ) * (((n+1 : ℕ) : ℂ) + s))

def majorant (n : ℕ) : ℝ := 1 / ((n+1 : ℕ) : ℝ)^2

def extension (s : ℂ) : ℂ := s * ∑' n : ℕ, term n s

theorem majorant_sum : Summable majorant :=
  (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)^2) 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ)))

theorem denom_le (n : ℕ) (s : ℂ) (hs : 0 ≤ s.re) :
    ((n+1 : ℕ) : ℝ) ≤ ‖((n+1 : ℕ) : ℂ) + s‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [Complex.add_re, Complex.natCast_re]
  exact le_add_of_nonneg_right hs

theorem term_le (n : ℕ) (s : ℂ) (hs : 0 ≤ s.re) : ‖term n s‖ ≤ majorant n := by
  unfold term majorant
  rw [norm_div, norm_one, norm_mul, Complex.norm_natCast]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [sq]
  exact mul_le_mul_of_nonneg_left (denom_le n s hs) (by positivity)

theorem term_diff (n : ℕ) : DifferentiableOn ℂ (term n) rightDomain := by
  unfold term
  refine (differentiableOn_const (1:ℂ)).div
    ((differentiableOn_const ((n+1 : ℕ) : ℂ)).mul
      ((differentiableOn_const ((n+1 : ℕ) : ℂ)).add differentiableOn_id)) ?_
  intro s hs
  change (1:ℝ)/2 < s.re at hs
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) ?_
  exact norm_pos_iff.mp
    (lt_of_lt_of_le (by positivity) (denom_le n s (by linarith)))

theorem extension_diff : DifferentiableOn ℂ extension rightDomain := by
  have ho : IsOpen rightDomain := isOpen_lt continuous_const Complex.continuous_re
  have hs : DifferentiableOn ℂ (fun s => ∑' n : ℕ, term n s) rightDomain := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (F := term) majorant_sum term_diff ho ?_
    intro n s h
    change (1:ℝ)/2 < s.re at h
    exact term_le n s (by linarith)
  exact differentiableOn_id.mul hs

theorem extension_hasSum (k : ℕ) :
    HasSum (fun n : ℕ => (k:ℂ) * term n (k:ℂ)) (extension (k:ℂ)) := by
  have hs : Summable (fun n : ℕ => term n (k:ℂ)) :=
    majorant_sum.of_norm_bounded (fun n => term_le n k (by simp))
  exact hs.hasSum.mul_left (k:ℂ)

def shift (k n : ℕ) : ℂ := 1 / ((n+(k+1) : ℕ) : ℂ)

theorem step (k n : ℕ) :
    ((k+1 : ℕ) : ℂ) * term n ((k+1 : ℕ) : ℂ) - (k:ℂ) * term n (k:ℂ) =
      shift k n - shift k (n+1) := by
  have ea : ((n+(k+1) : ℕ) : ℂ) = ((n+1 : ℕ) : ℂ) + (k:ℂ) := by
    rw [show n+(k+1) = n+1+k by omega, Nat.cast_add (n+1) k]
  have eb : ((n+1+(k+1) : ℕ) : ℂ) =
      ((n+1 : ℕ) : ℂ) + ((k+1 : ℕ) : ℂ) := Nat.cast_add _ _
  have hn : ((n+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha : ((n+1 : ℕ) : ℂ) + (k:ℂ) ≠ 0 := by
    rw [← ea]
    exact Nat.cast_ne_zero.mpr (by omega)
  have hb : ((n+1 : ℕ) : ℂ) + ((k+1 : ℕ) : ℂ) ≠ 0 := by
    rw [← eb]
    exact Nat.cast_ne_zero.mpr (by omega)
  unfold term shift
  rw [ea, eb]
  field_simp <;> push_cast <;> ring

theorem extension_succ (k : ℕ) :
    extension ((k+1 : ℕ) : ℂ) - extension (k:ℂ) = 1 / ((k+1 : ℕ) : ℂ) := by
  have hlim := ((extension_hasSum (k+1)).sub (extension_hasSum k)).tendsto_sum_nat
  simp only [step, Finset.sum_range_sub' (shift k)] at hlim
  have ht : Tendsto (shift k) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat (k+1)).mpr (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℂ))
  have hs := (tendsto_const_nhds (x := shift k 0)).sub ht
  have he := tendsto_nhds_unique hlim hs
  rw [sub_zero] at he
  simpa only [shift, Nat.zero_add] using he

theorem extension_nat (k : ℕ) :
    extension (k:ℂ) = ((URHConditional.harmonic k : ℝ) : ℂ) := by
  induction k with
  | zero =>
    simp [extension, URHConditional.harmonic, show Icc 1 (0:ℕ) = ∅ by decide]
  | succ k ih =>
    change extension ((k+1 : ℕ) : ℂ) = ((URHConditional.harmonic (k+1) : ℝ) : ℂ)
    have eq : Icc 1 (k+1) = insert (k+1) (Icc 1 k) := by
      ext j
      simp only [mem_insert, mem_Icc]
      omega
    rw [sub_eq_iff_eq_add.mp (extension_succ k), ih]
    unfold URHConditional.harmonic
    rw [eq, sum_insert (show k+1 ∉ Icc 1 k by simp)]
    push_cast <;> rfl

end HarmonicSeries

open HarmonicSeries in
theorem harmonic_extension :
    ∃ (H : ℂ → ℂ) (A : ℝ), 0 < A ∧ DifferentiableOn ℂ H rightDomain ∧
      (∀ s ∈ rightDomain, ‖H s‖ ≤ A * ‖s‖) ∧
      ∀ i : ℕ, H (node i) = ((URHConditional.harmonic (6+i) : ℝ) : ℂ) := by
  let L : ℝ := ∑' n : ℕ, majorant n
  have hn : 0 ≤ L := tsum_nonneg fun n => by unfold majorant; positivity
  refine ⟨extension, L+1, by positivity, extension_diff, ?_, ?_⟩
  · intro s hs
    change (1:ℝ)/2 < s.re at hs
    have hu : ‖∑' n : ℕ, term n s‖ ≤ L :=
      tsum_of_norm_bounded majorant_sum.hasSum (fun n => term_le n s (by linarith))
    unfold extension
    rw [norm_mul, mul_comm ‖s‖]
    exact mul_le_mul_of_nonneg_right (hu.trans (by linarith)) (norm_nonneg _)
  · intro i
    rw [show node i = ((6+i : ℕ) : ℂ) by simp [node]]
    exact extension_nat _

end URHStrong
end
