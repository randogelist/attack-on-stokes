import FRONTIER10B.Spine.C10Atoms
import Mathlib

/-! C10. Rational approximation of an exact real representation of a
rational block. All nodes and weights approach their targets from below.
This retains the support bound, including any zero-weight padding. -/
set_option autoImplicit false
noncomputable section
namespace FRONTIER10B.C10

open Filter
open scoped Topology

/-- At most m real atoms, with zero weights allowed to fill unused slots. -/
def RealRep (m : ℕ) (f : ℕ → ℚ) : Prop :=
  ∃ t w : Fin m → ℝ, (∀ l, 0 ≤ t l ∧ t l ≤ 1 ∧ 0 ≤ w l) ∧
    ∀ i : Fin m, (f i.val : ℝ) = ∑ l, w l *
      ((x i.val : ℝ) / (1 + ((x i.val : ℝ)^2 - 1) * t l))

private theorem from_below {z : ℝ} (hz : 0 ≤ z) :
    ∃ q : ℕ → ℚ, (∀ n, 0 ≤ q n ∧ (q n : ℝ) ≤ z) ∧
      Tendsto (fun n => (q n : ℝ)) atTop (𝓝 z) := by
  rcases hz.eq_or_lt with h | h
  · subst z
    refine ⟨fun _ => 0, by simp, ?_⟩
    simp only [Rat.cast_zero]
    exact tendsto_const_nhds
  have hb (n : ℕ) : ∃ q : ℚ, 0 ≤ q ∧ (q : ℝ) ≤ z ∧
      z - 1 / ((n+1 : ℕ) : ℝ) ≤ (q : ℝ) := by
    have hlt : max 0 (z - 1 / ((n+1 : ℕ) : ℝ)) < z :=
      max_lt h (sub_lt_self _ (by positivity))
    obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hlt
    have h0 : (0 : ℝ) ≤ q := (le_max_left _ _).trans hq.le
    exact ⟨q, by exact_mod_cast h0, hq'.le, (le_max_right _ _).trans hq.le⟩
  choose q hq using hb
  refine ⟨q, fun n => ⟨(hq n).1, (hq n).2.1⟩, ?_⟩
  have hi : Tendsto (fun n : ℕ => 1 / ((n+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 tendsto_one_div_atTop_nhds_zero_nat
  have hl : Tendsto (fun n : ℕ => z - 1 / ((n+1 : ℕ) : ℝ)) atTop (𝓝 z) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := z)).sub hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (hq n).2.2) (fun n => (hq n).2.1)

private theorem atom_limit (i : ℕ) {t w : ℝ} (ht : 0 ≤ t)
    {q v : ℕ → ℚ} (hq : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 t))
    (hv : Tendsto (fun n => (v n : ℝ)) atTop (𝓝 w)) :
    Tendsto (fun n => ((v n * κ (q n) i : ℚ) : ℝ)) atTop
      (𝓝 (w * ((x i : ℝ) / (1 + ((x i : ℝ)^2 - 1) * t)))) := by
  have hx : (1 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast one_le_x i
  have hc : 0 ≤ (x i : ℝ)^2 - 1 := by nlinarith [sq_nonneg ((x i : ℝ)-1)]
  have hd : 0 < 1 + ((x i : ℝ)^2 - 1) * t :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc ht)
  unfold κ den
  push_cast
  exact hv.mul ((tendsto_const_nhds (x := (x i : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (x i : ℝ)^2 - 1)).mul hq)) hd.ne')

/-- One list approximates all m coordinates simultaneously. -/
theorem approx {m : ℕ} {f : ℕ → ℚ} (h : RealRep m f) {ε : ℚ} (he : 0 < ε) :
    ∃ p : Atoms m, Valid p ∧ ∀ i : Fin m, |f i.val - model p i.val| ≤ ε := by
  obtain ⟨t,w,hbounds,heq⟩ := h
  choose q hq using fun l => from_below (hbounds l).1
  choose v hv using fun l => from_below (hbounds l).2.2
  let p (n : ℕ) : Atoms m := ⟨fun l => q l n, fun l => v l n⟩
  have hp (n : ℕ) : Valid (p n) := by
    intro l
    refine ⟨((hq l).1 n).1, ?_, ((hv l).1 n).1⟩
    have h1 := ((hq l).1 n).2.trans (hbounds l).2.1
    change q l n ≤ 1
    exact_mod_cast h1
  have hs (i : Fin m) : Tendsto (fun n => (model (p n) i.val : ℝ))
      atTop (𝓝 (f i.val : ℝ)) := by
    rw [heq i]
    unfold model
    simp only [Rat.cast_sum]
    refine tendsto_finsetSum
      (f := fun l n => ((v l n * κ (q l n) i.val : ℚ) : ℝ)) Finset.univ fun l _ => ?_
    exact atom_limit i.val (q := q l) (v := v l) (hbounds l).1 (hq l).2 (hv l).2
  have he' : (0 : ℝ) < ε := by exact_mod_cast he
  have hall : ∀ᶠ n in atTop, ∀ i : Fin m, |f i.val - model (p n) i.val| ≤ ε := by
    apply Filter.eventually_all.mpr
    intro i
    filter_upwards [Metric.tendsto_nhds.mp (hs i) (ε : ℝ) he'] with n hn
    rw [dist_comm, Real.dist_eq] at hn
    exact_mod_cast hn.le
  obtain ⟨n, hn⟩ := hall.exists
  exact ⟨p n, hp n, hn⟩

end FRONTIER10B.C10
end
