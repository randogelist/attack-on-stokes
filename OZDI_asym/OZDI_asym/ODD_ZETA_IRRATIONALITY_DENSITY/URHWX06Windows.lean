import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX06Count

/-!
# WX-06. An equivalent test using the existing WX-04 root windows

Each completion zero has at least one nearby polynomial root. In the
opposite direction the window partition excludes any unaccounted root
from the fixed disk. The radius is chosen before the prime cutoff.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX06

open Filter GrandReadout
open scoped Topology

variable {Z : ℂ → Prop} {D : Completion Z} {E : EulerData}

/-- Multiplicity one is enough for the obstruction. The index zero is
available since the order of every genuine completion zero is positive. -/
theorem persistent_of_windows (W : ∀ N, RootWindow D E N) : Persistent D.H E := by
  intro z hz ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt |z.im|
  let i : D.Root := ⟨z, hz⟩
  let k : Fin (D.mass i) := ⟨0, (D.order_pos z).mp hz⟩
  have hi : i ∈ (W N).sites := (W N).covers i (hN.trans (lt_add_of_pos_right _ zero_lt_one))
  have near := near_limit i.val ((W N).root i k) ((W N).near i hi k)
  filter_upwards [(W N).partition, Metric.tendsto_nhds.mp near ε hε] with X hp hd
  refine ⟨(W N).root i k X, ?_, by simpa only [dist_eq_norm] using hd⟩
  rw [hp.2, Multiset.mem_add]
  exact .inl (Multiset.mem_sum.mpr
    ⟨i, hi, Multiset.mem_map.mpr ⟨k, by simp only [Finset.mem_val, Finset.mem_univ], rfl⟩⟩)

/-- Under the line law, eventually no counted root remains in a fixed disk. -/
theorem count_eventually_zero (W : ∀ N, RootWindow D E N)
    (axis : ∀ z, D.H z = 0 → z.re = 0) (N : ℕ) :
    ∀ᶠ X in atTop, rootCount E X (N : ℝ) = 0 := by
  have near : ∀ᶠ X in atTop, ∀ i ∈ (W N).sites, ∀ k : Fin (D.mass i),
      scale X * ‖(W N).root i k X - i.val‖ ≤ 1 := by
    refine (eventually_all_finset _).mpr fun i hi => ?_
    exact eventually_all.mpr ((W N).near i hi)
  filter_upwards [(W N).partition, near] with X hp hb
  unfold rootCount
  rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
  intro z hz hcount
  rw [hp.2, Multiset.mem_add] at hz
  rcases hz with hinside | hrest
  · obtain ⟨i, hi, hw⟩ := Multiset.mem_sum.mp hinside
    obtain ⟨k, _, rfl⟩ := Multiset.mem_map.mp hw
    have hr : |((W N).root i k X).re| ≤ ‖(W N).root i k X - i.val‖ := by
      simpa only [Complex.sub_re, axis i.val i.property, sub_zero] using
        Complex.abs_re_le_norm ((W N).root i k X - i.val)
    exact hcount.2.not_ge ((mul_le_mul_of_nonneg_left hr (scale_nonneg X)).trans (hb i hi k))
  · linarith only [hcount.1, hp.1 z hrest]

theorem line_iff_windowTest (W : ∀ N, RootWindow D E N) :
    (∀ s, Z s → s.re = (1:ℝ)/2) ↔ WindowTest E := by
  constructor
  · intro line M
    have axis (z : ℂ) (hz : D.H z = 0) : z.re = 0 := by
      have hm := (D.marks (uncenter z)).mpr (by rwa [center_uncenter])
      have hh : z.re + 1/2 = 1/2 := line _ hm
      linarith
    exact ((count_eventually_zero W axis M).mono fun _ he => he.le.trans (Nat.zero_le _)).frequently
  · exact line_of_windowTest D.fe (fun s => (D.marks s).mp) (persistent_of_windows W)

theorem budget_iff_windowTest {B R A : ℕ → ℝ} (read : AxisReadout Z B R A)
    (W : ∀ N, RootWindow D E N) : Budget B R A ↔ WindowTest E :=
  (budget_iff_line read).trans (line_iff_windowTest W)

end Secondgen.Admission.OddURH.WX06

end
