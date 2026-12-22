import FRONTIER10C.Spine.Sampling
import FRONTIER10C.Spine.Truncation

/-!
E09. The finite window has one variable Y_k per factorial index k.
Substitution Y_k ↦ Z^(k!) collects terms by weight. A second substitution
kills variables outside the selected window and relabels the others.
-/

set_option autoImplicit false
open scoped Classical
open MvPolynomial

namespace FRONTIER10C
noncomputable section
namespace Window

def factorPower (k : ℕ) : Series := PowerSeries.X ^ Nat.factorial k

private theorem product_eq_power (b : ℕ →₀ ℕ) (S : Finset ℕ) :
    (∏ k ∈ S, factorPower k ^ b k) =
      (PowerSeries.X : Series) ^ (∑ k ∈ S, b k * Nat.factorial k) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    rw [Finset.prod_insert hk, Finset.sum_insert hk, pow_add, ih,
        factorPower, ← pow_mul, Nat.mul_comm (b k)]

theorem collect_monomial (b : ℕ →₀ ℕ) (c : ℚ) :
    aeval factorPower (monomial b c) =
      PowerSeries.C c * (PowerSeries.X : Series) ^ sampleWeight b := by
  rw [aeval_monomial, ← PowerSeries.C_eq_algebraMap]
  exact congrArg (fun H : Series => PowerSeries.C c * H) (product_eq_power b b.support)

theorem collect_coeff (B : MvPolynomial ℕ ℚ) (m : ℕ) :
    PowerSeries.coeff m (aeval factorPower B) =
      ∑ b ∈ B.support, if sampleWeight b = m then coeff b B else 0 := by
  conv_lhs => rw [B.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [collect_monomial, PowerSeries.coeff_C_mul_X_pow]
  by_cases h : sampleWeight b = m
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

variable {s J n r : ℕ} {w : Fin s → Path}

private theorem marker_depth_le (u : Path) (d : ℕ) : d ≤ marker u d := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (marker_strict u (Nat.lt_succ_self d)))

private theorem window_term (w : Fin s → Path) (u : Slot s J) (m d : ℕ) :
    PowerSeries.coeff m (aeval factorPower
      (C ((marker (w u.1) (d+1) : ℚ) ^ u.2.val) * X (key (w u.1) (d+1)))) =
      if marker (w u.1) (d+1) = m then (m : ℚ) ^ u.2.val else 0 := by
  rw [map_mul, aeval_C, aeval_X, ← PowerSeries.C_eq_algebraMap,
      factorPower, PowerSeries.coeff_C_mul_X_pow]
  change (if m = marker (w u.1) (d+1)
      then (marker (w u.1) (d+1) : ℚ) ^ u.2.val else 0) = _
  by_cases h : marker (w u.1) (d+1) = m
  · rw [if_pos h.symm, if_pos h, h]
  · rw [if_neg (Ne.symm h), if_neg h]

/-- At degree m, all depths beyond m are invisible. -/
theorem jet_coeff (w : Fin s → Path) (u : Slot s J) {m : ℕ} (hm : m ≤ r) :
    PowerSeries.coeff m (jet (w u.1, u.2.val)) =
      PowerSeries.coeff m (aeval factorPower (windowRow w r u)) := by
  rw [jet, PowerSeries.coeff_mk, jetCoeff, windowRow, map_sum, map_sum]
  simp_rw [window_term w u m]
  refine Finset.sum_subset
    (f := fun d => if marker (w u.1) (d+1) = m then (m : ℚ) ^ u.2.val else 0)
    (Finset.range_mono hm) ?_
  intro d _ hd
  apply if_neg
  have hmd : m ≤ d := Nat.le_of_not_gt (fun h => hd (Finset.mem_range.mpr h))
  exact (lt_of_lt_of_le (Nat.lt_succ_of_le hmd) (marker_depth_le (w u.1) (d+1))).ne'

/-- The window expansion is valid for arbitrary polynomials, even when
the paths have coincident early prefixes. -/
theorem expand_coeff (w : Fin s → Path) (P : MvPolynomial (Slot s J) ℚ)
    {m : ℕ} (hm : m ≤ r) :
    let B := aeval (windowRow w r) P
    PowerSeries.coeff m (aeval (fun i : Slot s J => jet (w i.1, i.2.val)) P) =
      ∑ b ∈ B.support, if sampleWeight b = m then coeff b B else 0 := by
  refine Eq.trans ?_ (collect_coeff (aeval (windowRow w r) P) m)
  rw [comp_aeval_apply]
  refine Truncation.coeff_congr (fun i : Slot s J => jet (w i.1, i.2.val))
    (fun i => aeval factorPower (windowRow w r i)) (r+1) ?_ P m (by omega)
  intro u k hk
  exact jet_coeff w u (by omega)

private theorem kill_key (e : Slot s J ↪ ℕ) (u : Slot s J) :
    killCompl e.injective (X (e u) : MvPolynomial ℕ ℚ) = X u := by
  rw [← rename_X e u, killCompl_rename_app]

private theorem kill_off_key (e : Slot s J ↪ ℕ) {k : ℕ} (hk : k ∉ Set.range e) :
    killCompl e.injective (X k : MvPolynomial ℕ ℚ) = 0 := by
  rw [killCompl, aeval_X, dif_neg hk]

/-- The filter is expressed on depths d+1, hence the minus one in the
embedding of the column index b. The condition n ≥ 1 avoids underflow. -/
theorem restrict_row (hn : 1 ≤ n) (hr : n + J ≤ r)
    (hsep : Function.Injective (fun i => key (w i) n)) (u : Slot s J) :
    killCompl (sampleKeys J hsep).injective (windowRow w r u) = row w n u := by
  let e := sampleKeys J hsep
  let off := fun b : Fin (J+1) => n + b.val - 1
  let T := Finset.univ.image off
  let F : ℕ → MvPolynomial ℕ ℚ := fun d =>
    C ((marker (w u.1) (d+1) : ℚ) ^ u.2.val) * X (key (w u.1) (d+1))
  have hd (b : Fin (J+1)) : off b + 1 = n + b.val := by
    dsimp only [off]
    omega
  have hInj : Function.Injective off := by
    intro b c h
    exact Fin.ext (Nat.add_left_cancel ((hd b).symm.trans
      ((congrArg (fun d : ℕ => d + 1) h).trans (hd c))))
  have hsub : T ⊆ Finset.range r := by
    intro d h
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp h
    apply Finset.mem_range.mpr
    have hdepth := hd b
    have hbound := b.isLt
    omega
  have hzero (d : ℕ) (h : d ∉ T) : killCompl e.injective (F d) = 0 := by
    have hmiss : key (w u.1) (d+1) ∉ Set.range e := by
      rintro ⟨⟨j,b⟩, he⟩
      have hdepth := (selected_key_owner hsep (i := j) (j := u.1)
        (d := n + b.val) (m := d+1) (Nat.le_add_right _ _) he).2
      exact h (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, by
        have := hd b
        omega⟩)
    dsimp only [F]
    rw [map_mul, kill_off_key e hmiss, mul_zero]
  have hhit (b : Fin (J+1)) :
      killCompl e.injective (F (off b)) =
        C ((marker (w u.1) (n + b.val) : ℚ) ^ u.2.val) * X (u.1,b) := by
    dsimp only [F]
    rw [hd b, map_mul, killCompl_C]
    exact congrArg (fun Y : MvPolynomial (Slot s J) ℚ =>
      C ((marker (w u.1) (n + b.val) : ℚ) ^ u.2.val) * Y) (kill_key e (u.1,b))
  change killCompl e.injective (∑ d ∈ Finset.range r, F d) = _
  rw [map_sum]
  calc
    _ = ∑ d ∈ T, killCompl e.injective (F d) :=
      (Finset.sum_subset (f := fun d => killCompl e.injective (F d)) hsub
        (fun d _ h => hzero d h)).symm
    _ = row w n u := by
      dsimp only [T]
      rw [Finset.sum_image hInj.injOn]
      exact Finset.sum_congr rfl fun b _ => hhit b

theorem restrict_coeff (hn : 1 ≤ n) (hr : n + J ≤ r)
    (hsep : Function.Injective (fun i => key (w i) n))
    (P : MvPolynomial (Slot s J) ℚ) (v : Slot s J →₀ ℕ) :
    coeff (v.embDomain (sampleKeys J hsep)) (aeval (windowRow w r) P) =
      coeff v (aeval (row w n) P) := by
  rw [Finsupp.embDomain_eq_mapDomain (sampleKeys J hsep),
      ← coeff_killCompl (sampleKeys J hsep).injective, comp_aeval_apply]
  simp only [restrict_row hn hr hsep]

end Window

theorem window_expansion : WindowExpansion := by
  intro s J w u c r m hm
  exact Window.expand_coeff w (monomial u c) hm

theorem window_restriction : WindowRestriction := by
  intro s J n r w hn hr hsep u c v
  exact Window.restrict_coeff hn hr hsep (monomial u c) v

theorem e09 : E09 := E09_of_window window_expansion window_restriction

end
end FRONTIER10C
