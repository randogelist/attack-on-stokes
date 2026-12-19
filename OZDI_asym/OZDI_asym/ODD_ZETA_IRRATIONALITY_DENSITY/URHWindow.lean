import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHVariation

/-!
# Variation of the normalized reciprocal differences

The ratio changes by at most 96/(k+1) in one step. On an interval
between consecutive squares the squared ratios are therefore within
1536/(j+1) of one another, uniformly in the conductor.
-/

noncomputable section

namespace Secondgen.Admission.OddURH

def SmoothMoments (c : ℕ → ℂ) : Prop :=
  (∀ k, ‖c k‖ ≤ major k) ∧ ∀ k : ℕ, ‖c (k+1) - c k‖ ≤ 8 / ((k:ℝ)+1)^2

variable {c : ℕ → ℂ}

theorem SmoothMoments.ratio_bounds (h : SmoothMoments c) (k : ℕ) :
    ratio c k ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (norm_nonneg _) (major_pos k).le,
    (div_le_one (major_pos k)).mpr (h.1 k)⟩

private theorem ratio_mul (c : ℕ → ℂ) (k : ℕ) :
    ratio c k * major k = ‖c k‖ :=
  div_mul_cancel₀ _ (major_pos k).ne'

theorem SmoothMoments.ratio_step (h : SmoothMoments c) (k : ℕ) :
    |ratio c (k+1) - ratio c k| ≤ 96 / ((k:ℝ)+1) := by
  let x := (k:ℝ)+1
  have hx : 0 < x := by unfold x; positivity
  have hr := h.ratio_bounds (k+1)
  have he : (ratio c (k+1) - ratio c k) * major k =
      (‖c (k+1)‖ - ‖c k‖) - ratio c (k+1) * (major (k+1) - major k) := by
    rw [sub_mul, mul_sub, ratio_mul c k, ratio_mul c (k+1)]
    ring
  have hb : |ratio c (k+1) - ratio c k| * major k ≤ 8 / x^2 + 8 / x^2 := by
    rw [← abs_of_pos (major_pos k), ← abs_mul, he]
    refine (abs_sub _ _).trans (add_le_add
      ((abs_norm_sub_norm_le _ _).trans (h.2 k)) ?_)
    rw [abs_mul, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans (major_step k)
  apply (mul_le_mul_iff_left₀ (major_pos k)).mp
  refine hb.trans ?_
  calc
    8 / x^2 + 8 / x^2 = (96 / x) * (1 / (6*x)) := by field_simp <;> ring
    _ ≤ 96 / x * major k := mul_le_mul_of_nonneg_left (major_lower k) (by positivity)

theorem SmoothMoments.square_step (h : SmoothMoments c) (k : ℕ) :
    |(ratio c (k+1))^2 - (ratio c k)^2| ≤ 192 / ((k:ℝ)+1) := by
  obtain ⟨hl,hu⟩ := h.ratio_bounds (k+1)
  obtain ⟨hl',hu'⟩ := h.ratio_bounds k
  rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hl hl')]
  refine (mul_le_mul (add_le_add hu hu') (h.ratio_step k) (abs_nonneg _)
    (by norm_num)).trans_eq ?_
  ring

private theorem steps_from {u : ℕ → ℝ}
    (hu : ∀ k : ℕ, |u (k+1) - u k| ≤ 192 / ((k:ℝ)+1)) (l i : ℕ) :
    |u (l+i) - u l| ≤ i * (192 / ((l:ℝ)+1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi : |u (l+i+1) - u (l+i)| ≤ 192 / ((l:ℝ)+1) := by
      refine (hu _).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_)
      rw [Nat.cast_add]
      linarith only [Nat.cast_nonneg (α := ℝ) i]
    rw [Nat.cast_succ, ← Nat.add_assoc, add_mul, one_mul, add_comm (_ * _)]
    exact (abs_sub_le _ (u (l+i)) _).trans (add_le_add hi ih)

private theorem SmoothMoments.from_square (h : SmoothMoments c) {j k : ℕ}
    (hl : j^2 ≤ k) (hu : k < (j+1)^2) :
    |(ratio c k)^2 - (ratio c (j^2))^2| ≤ 768 / ((j:ℝ)+1) := by
  have hb := steps_from (u := fun i => (ratio c i)^2) h.square_step (j^2) (k-j^2)
  rw [Nat.add_sub_of_le hl, Nat.cast_pow] at hb
  have hlen : ((k-j^2 : ℕ) : ℝ) ≤ 2*(j:ℝ) := by
    exact_mod_cast (show k-j^2 ≤ 2*j by nlinarith [Nat.sub_add_cancel hl])
  refine hb.trans ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans ?_)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [sq_nonneg ((j:ℝ)-1), sq_nonneg (j:ℝ)]

def InWindow (j k : ℕ) : Prop := j^2 ≤ k ∧ k < (j+1)^2

theorem SmoothMoments.in_window (h : SmoothMoments c) {j k a : ℕ}
    (hk : InWindow j k) (ha : InWindow j a) :
    |(ratio c k)^2 - (ratio c a)^2| ≤ 1536 / ((j:ℝ)+1) := by
  have h₁ := h.from_square hk.1 hk.2
  have h₂ := h.from_square ha.1 ha.2
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem smooth_dirichlet {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    SmoothMoments (delta (samples χ.LFunction)) :=
  ⟨dirichlet_major χ, dirichlet_step χ⟩

#print axioms SmoothMoments.ratio_step
#print axioms SmoothMoments.in_window
#print axioms smooth_dirichlet

end Secondgen.Admission.OddURH

end
