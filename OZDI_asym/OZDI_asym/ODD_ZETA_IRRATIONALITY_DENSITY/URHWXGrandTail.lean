import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWXGrandPolynomial

/-!
# Inverse-square tails from counts in dyadic disks

All sums use the original root multiset. The estimate applies to any
submultiset beyond the cutoff, so the choice of local root labels and the
order of the two limits in SmallTail do not affect the bound.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.GrandReadout

open Filter RootWindow
open scoped Topology

/-- Count all occurrences, including repeated polynomial roots. -/
def diskCount (s : Multiset ℂ) (n : ℕ) : ℕ :=
  (s.filter (fun z => ‖z‖ ≤ (2 : ℝ)^n)).card

/-- A common subquadratic count for all large prime cutoffs. The factor
q is the growth in the count when the radius doubles. -/
def DyadicCount (E : EulerData) : Prop :=
  ∃ C q : ℝ, 0 ≤ C ∧ 0 < q ∧ q < 4 ∧ ∀ᶠ X in atTop, ∀ n : ℕ,
    (diskCount (E.poly X).roots n : ℝ) ≤ C * q^n

namespace DyadicCount

private theorem outer_sum_le (m : ℕ) (s : Multiset ℂ)
    (lo : ∀ z ∈ s, (2 : ℝ)^m ≤ ‖z‖) :
    total (fun z => 1 / ‖z‖^2) s ≤ (s.card : ℝ) / 4^m := by
  rw [total_apply]
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : (4 : ℝ)^m ≤ ‖a‖^2 := by
      calc
        (4 : ℝ)^m = ((2 : ℝ)^m)^2 := by
          rw [← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
        _ ≤ _ := pow_le_pow_left₀ (by positivity) (lo a (Multiset.mem_cons_self _ _)) 2
    have hs := ih (fun z hz => lo z (Multiset.mem_cons.mpr (.inr hz)))
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      add_div, add_comm ((s.card : ℝ) / 4^m)]
    exact add_le_add (div_le_div_of_nonneg_left zero_le_one (by positivity) ha) hs

private theorem step {C q : ℝ} (hq : q < 4) (m : ℕ) :
    C * q^(m+1) / 4^m + C * q / (1 - q/4) * (q/4)^(m+1) =
      C * q / (1 - q/4) * (q/4)^m := by
  have hn : 1 - q/4 ≠ 0 := by linarith
  have he : C * q^(m+1) / 4^m = (C * q) * (q/4)^m := by
    rw [pow_succ, div_pow]
    ring
  rw [he, pow_succ (q/4)]
  calc
    _ = (C * q / (1 - q/4) * (1 - q/4)) * (q/4)^m +
        C * q / (1 - q/4) * ((q/4)^m * (q/4)) := by rw [div_mul_cancel₀ _ hn]
    _ = _ := by ring

/-- Split off one shell at a time. The induction parameter bounds the
number of shells needed to contain this particular finite multiset. -/
private theorem shells {C q : ℝ} (hC : 0 ≤ C) (hq : 0 < q) (hq4 : q < 4)
    (s : Multiset ℂ) (hc : ∀ n, (diskCount s n : ℝ) ≤ C * q^n)
    (k m : ℕ) (t : Multiset ℂ) (ht : t ≤ s)
    (lo : ∀ z ∈ t, (2 : ℝ)^m ≤ ‖z‖)
    (hi : ∀ z ∈ t, ‖z‖ < (2 : ℝ)^(m+k)) :
    total (fun z => 1 / ‖z‖^2) t ≤ C * q / (1 - q/4) * (q/4)^m := by
  induction k generalizing m t with
  | zero =>
    have hempty : t = 0 := by
      refine Multiset.eq_zero_iff_forall_notMem.mpr (fun z hz => ?_)
      exact (hi z hz).not_ge (lo z hz)
    rw [hempty, map_zero]
    have hden : 0 < 1 - q/4 := by linarith
    positivity
  | succ k ih =>
    let p : ℂ → Prop := fun z => ‖z‖ ≤ (2 : ℝ)^(m+1)
    let _ : DecidablePred p := fun z => inferInstanceAs (Decidable (‖z‖ ≤ (2 : ℝ)^(m+1)))
    let a := t.filter p
    let b := t.filter (fun z => ¬p z)
    have hab : a + b = t := Multiset.filter_add_not p t
    have ha : (a.card : ℝ) ≤ C * q^(m+1) := by
      have hh : a.card ≤ diskCount s (m+1) :=
        Multiset.card_le_card (Multiset.filter_le_filter p ht)
      exact (Nat.cast_le.mpr hh).trans (hc (m+1))
    have h₁ : total (fun z => 1 / ‖z‖^2) a ≤ C * q^(m+1) / 4^m :=
      (outer_sum_le m a (fun z hz => lo z (Multiset.mem_filter.mp hz).1)).trans
        (div_le_div_of_nonneg_right ha (by positivity))
    have h₂ : total (fun z => 1 / ‖z‖^2) b ≤ C * q / (1 - q/4) * (q/4)^(m+1) := by
      refine ih (m+1) b ((Multiset.filter_le _ _).trans ht) ?_ ?_
      · intro z hz
        exact (lt_of_not_ge (Multiset.mem_filter.mp hz).2).le
      · intro z hz
        rw [show m + 1 + k = m + (k+1) by omega]
        exact hi z (Multiset.mem_filter.mp hz).1
    rw [← hab, map_add]
    exact (add_le_add h₁ h₂).trans_eq (step hq4 m)

theorem tail_bound {C q : ℝ} (hC : 0 ≤ C) (hq : 0 < q) (hq4 : q < 4)
    (s : Multiset ℂ) (hc : ∀ n, (diskCount s n : ℝ) ≤ C * q^n)
    (m : ℕ) (t : Multiset ℂ) (ht : t ≤ s) (lo : ∀ z ∈ t, (2 : ℝ)^m ≤ ‖z‖) :
    total (fun z => 1 / ‖z‖^2) t ≤ C * q / (1 - q/4) * (q/4)^m := by
  classical
  have grow : Tendsto (fun k : ℕ => (2 : ℝ)^(m+k)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
      (tendsto_atTop_mono (fun k : ℕ => Nat.le_add_left k m) tendsto_id)
  have he : ∀ᶠ k in atTop, ∀ z ∈ t.toFinset, ‖z‖ < (2 : ℝ)^(m+k) :=
    (eventually_all_finset _).mpr (fun z _ => grow.eventually (eventually_gt_atTop ‖z‖))
  obtain ⟨k, hk⟩ := he.exists
  exact shells hC hq hq4 s hc k m t ht lo (fun z hz => hk z (Multiset.mem_toFinset.mpr hz))

/-- First choose a dyadic threshold independent of X, then increase the
disk radius N, then use the eventual partition at this fixed N. -/
theorem smallTail {Z : ℂ → Prop} {D : Completion Z} {E : EulerData}
    (h : DyadicCount E) (W : ∀ N, RootWindow D E N) : SmallTail W := by
  obtain ⟨C, q, hC, hq, hq4, hc⟩ := h
  intro ε hε
  have hlim : Tendsto (fun m : ℕ => C * q / (1 - q/4) * (q/4)^m) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ q/4)
        (by linarith : q/4 < 1)).const_mul (C * q / (1 - q/4))
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((2 : ℝ)^m))] with N hN
  filter_upwards [hc, (W N).partition] with X hcX hp
  have ht : (W N).rest X ≤ (E.poly X).roots := by
    rw [hp.2]
    exact Multiset.le_add_left _ _
  refine (tail_bound hC hq hq4 _ hcX m _ ht ?_).trans (le_of_lt hm)
  intro z hz
  exact hN.trans ((le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 3)).trans (hp.1 z hz))

end DyadicCount

end Secondgen.Admission.OddURH.GrandReadout

end
