import FRONTIER10B.Spine.C10Atoms

/-! C10. A rational separating vector excludes a fit on a specified
finite dictionary. This implication uses no existence theorem for a
separator and makes no assertion about nodes outside the dictionary. -/
set_option autoImplicit false
namespace FRONTIER10B.C10

open URHConditional URHConditional.S01Core Finset

variable {m r : ℕ} {c : Code} {τ : ℚ} {S : Finset ℚ} {y : Fin m → ℚ}

def score (y : Fin m → ℚ) (f : ℕ → ℚ) : ℚ := ∑ i, y i * f i.val

/-- All columns have nonpositive score. The whole tolerance box has
strictly positive score, including its boundary. -/
def Separates (c : Code) (m : ℕ) (τ : ℚ) (S : Finset ℚ) (y : Fin m → ℚ) : Prop :=
  (∀ t ∈ S, score y (κ t) ≤ 0) ∧
  τ / (m : ℚ)^3 * (∑ i, |y i|) < score y (sample c m)

instance (c : Code) (m : ℕ) (τ : ℚ) (S : Finset ℚ) (y : Fin m → ℚ) :
    Decidable (Separates c m τ S y) := by
  unfold Separates
  infer_instance

theorem score_model (y : Fin m → ℚ) (p : Atoms r) :
    score y (model p) = ∑ l, p.wt l * score y (κ (p.node l)) := by
  unfold score model
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Zero weights do not constrain the location of their padding nodes. -/
theorem separator_sound (h : Separates c m τ S y) (p : Atoms r)
    (hs : ∀ l, 0 < p.wt l → p.node l ∈ S) : ¬ Accept c m τ p := by
  intro hp
  have hm : score y (model p) ≤ 0 := by
    rw [score_model]
    apply Finset.sum_nonpos
    intro l _
    rcases (hp.2.1 l).2.2.eq_or_lt with hz | ht
    · simp only [← hz, zero_mul, le_refl]
    · exact mul_nonpos_of_nonneg_of_nonpos ht.le (h.1 _ (hs l ht))
  have hb : score y (sample c m) - score y (model p) ≤
      τ / (m : ℚ)^3 * (∑ i, |y i|) := by
    unfold score
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_comm (τ / (m : ℚ)^3)]
    exact mul_le_mul_of_nonneg_left (hp.2.2 i) (abs_nonneg _)
  linarith only [h.2, hb, hm]

/-- At the original tolerance a strict separator excludes every list
of dictionary nodes, regardless of length or repetition. -/
theorem dual_no_accept (h : Separates c m 2 S y) (p : Atoms r)
    (hs : ∀ l, p.node l ∈ S) : ¬ Accept c m 2 p :=
  separator_sound h p fun l _ => hs l

theorem dual_no_check (h : Separates c m 2 S y) (p : Atoms r)
    (hs : ∀ l, p.node l ∈ S) : check c m 2 p = false := by
  cases hc : check c m 2 p with
  | false => rfl
  | true => exact (dual_no_accept h p hs ((check_iff c m 2 p).mp hc)).elim

end FRONTIER10B.C10
