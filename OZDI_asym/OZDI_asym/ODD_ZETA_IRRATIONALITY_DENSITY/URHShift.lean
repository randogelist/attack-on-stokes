import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHProfile

/-! Finite shifts preserve decay of the alternating binomial transform. -/

noncomputable section

namespace Secondgen.Admission.OddURH

open Filter
open scoped Topology

def Vanishing (f : ℕ → ℂ) : Prop := Tendsto (delta f) atTop (𝓝 0)

private theorem pascal_split (g : ℕ → ℂ) (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1 + 1), ((k + 1).choose j : ℂ) * g j) =
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * g j) +
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * g (j + 1)) := by
  have he : (∑ j ∈ Finset.range (k + 1 + 1), (k.choose j : ℂ) * g j) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℂ) * g j := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),
      Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ'] at he
  rw [Finset.sum_range_succ', ← he]
  simp only [Nat.choose_succ_succ, Nat.cast_add, add_mul, Finset.sum_add_distrib,
    Nat.choose_zero_right, Nat.cast_one]
  ring

theorem delta_shift_one (f : ℕ → ℂ) (k : ℕ) :
    delta (fun j => f (j + 1)) k = delta f k - delta f (k + 1) := by
  have he : delta f (k + 1) = delta f k - delta (fun j => f (j + 1)) k := by
    simpa only [delta, pow_succ, mul_one, neg_mul, mul_neg, ← mul_assoc,
      Finset.sum_neg_distrib, sub_eq_add_neg] using
      pascal_split (fun j => (-1 : ℂ) ^ j * f j) k
  rw [he, sub_sub_cancel]

private theorem vanishing_next {f : ℕ → ℂ} (h : Vanishing f) :
    Vanishing (fun j => f (j + 1)) := by
  unfold Vanishing at h ⊢
  have ht : Tendsto (fun k => delta f (k + 1)) atTop (𝓝 0) :=
    h.comp (tendsto_add_atTop_nat 1)
  have he : delta (fun j => f (j + 1)) = fun k => delta f k - delta f (k + 1) :=
    funext (delta_shift_one f)
  rw [he]
  simpa only [sub_zero] using h.sub ht

theorem Vanishing.shift {f : ℕ → ℂ} (h : Vanishing f) (l : ℕ) :
    Vanishing (fun j => f (l + j)) := by
  induction l with
  | zero => simpa only [Nat.zero_add] using h
  | succ l ih =>
    have he : (fun j => f (l.succ + j)) = (fun j => f (l + (j + 1))) := by
      funext j
      exact congrArg f (by omega)
    rw [he]
    exact vanishing_next (f := fun j => f (l+j)) ih

theorem Vanishing.sub {f g : ℕ → ℂ} (hf : Vanishing f) (hg : Vanishing g) :
    Vanishing (fun j => f j - g j) := by
  unfold Vanishing at hf hg ⊢
  have he : delta (fun j => f j - g j) = fun k => delta f k - delta g k := by
    funext k
    simp only [delta, mul_sub, Finset.sum_sub_distrib]
  rw [he]
  simpa only [sub_zero] using hf.sub hg

theorem zeta_vanishing : Vanishing (samples riemannZeta) := by
  have hc : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop := by
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using
      hc.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto (fun k : ℕ => 2 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hd
  unfold Vanishing
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero]
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun k => (zeta_major k).trans (major_bound k)) ht

#print axioms delta_shift_one
#print axioms Vanishing.shift
#print axioms Vanishing.sub
#print axioms zeta_vanishing

end Secondgen.Admission.OddURH

end
