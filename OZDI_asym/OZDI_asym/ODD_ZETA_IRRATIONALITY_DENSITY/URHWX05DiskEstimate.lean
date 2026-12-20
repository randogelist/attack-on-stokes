import OZDI_asym.ODD_ZETA_IRRATIONALITY_DENSITY.URHWX05Outer

/-!
# WX-05. The full reading as a limit of finite disk sums

One cofinal sequence of outer circles suffices. There is no restriction
on whether the circles or the smaller disks contain boundary zeros.
-/

set_option autoImplicit false
noncomputable section

namespace Secondgen.Admission.OddURH.WX05

open Filter Metric TheEndOfRH
open scoped Topology ComplexConjugate

theorem real_part_le_change (z : ℂ) : |z.re| ≤ ‖-conj z - z‖ := by
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [Complex.sub_re, Complex.neg_re, Complex.conj_re,
    show -z.re - z.re = -(2 * z.re) by ring, abs_neg, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg z.re]

namespace Completion

variable {H : StripLFamily} {m : H.Object} (C : Completion H m)

/-- The upper log modulus is o(R²) on a sequence of circles centered at 1/2. -/
def CircleGrowth : Prop :=
  ∃ R M : ℕ → ℝ, Tendsto R atTop atTop ∧
    Tendsto (fun n => M n / (R n)^2) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, 0 ≤ M n ∧
      ∀ z ∈ sphere ((1 : ℂ)/2) (R n), ‖C.J z‖ ≤ Real.exp (M n)

/-- Use the full closed disk of radius 4r and control J only at radius 16r. -/
theorem disk_error (j : ℕ) {r M : ℝ} (hr : 0 < r) (hm : 0 ≤ M)
    (ha : dist (shift (oddAnchor j : ℂ)) ((1 : ℂ)/2) < r)
    (hw : ‖mirror (shift (oddAnchor j : ℂ)) - shift (oddAnchor j : ℂ)‖ < r)
    (hb : ∀ z ∈ sphere ((1 : ℂ)/2) (16*r), ‖C.J z‖ ≤ Real.exp M) :
    |C.full j - ∑ s ∈ C.disk (4*r), fullTerm H m j s| ≤
      8 * ((M + (1 + |Real.log ‖C.J (shift (oddAnchor j : ℂ))‖|)) / r^2) *
        ‖mirror (shift (oddAnchor j : ℂ)) - shift (oddAnchor j : ℂ)‖ := by
  let a := shift (oddAnchor j : ℂ)
  have hn : C.J (mirror a) ≠ 0 := by
    intro h
    have hh := C.mirror_zero h
    rw [mirror_twice] at hh
    exact C.anchor_ne_zero j hh
  have hh := C.remainder_change hr hm ha hw (C.anchor_ne_zero j) hn hb
  rw [C.remainder_mirror] at hh
  rw [← C.remainder_anchor]
  exact (real_part_le_change _).trans hh

/-- All anchors work on the same sequence of disks. -/
theorem disk_convergence {R M : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (hm : Tendsto (fun n => M n / (R n)^2) atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, 0 ≤ M n ∧
      ∀ z ∈ sphere ((1 : ℂ)/2) (R n), ‖C.J z‖ ≤ Real.exp (M n)) (j : ℕ) :
    Tendsto (fun n => ∑ s ∈ C.disk (R n / 4), fullTerm H m j s) atTop (𝓝 (C.full j)) := by
  let a := shift (oddAnchor j : ℂ)
  let K := 1 + |Real.log ‖C.J a‖|
  let r := fun n => R n / 16
  have ht : Tendsto r atTop atTop := hr.atTop_div_const (by norm_num)
  have hs : Tendsto (fun n => (M n + K) / r n ^ 2) atTop (𝓝 0) := by
    have hK : Tendsto (fun n => K / (R n)^2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 2 ≠ (0 : ℕ))).comp hr)
    have h := (hm.add hK).const_mul (256 : ℝ)
    rw [add_zero, mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hr.eventually (eventually_gt_atTop 0)] with n hn
    unfold r
    field_simp
    ring
  have hl := (hs.const_mul 8).mul_const ‖mirror a - a‖
  rw [mul_zero, zero_mul] at hl
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hb, ht.eventually (eventually_gt_atTop 0),
    ht.eventually (eventually_gt_atTop (dist a ((1 : ℂ)/2))),
    ht.eventually (eventually_gt_atTop ‖mirror a - a‖),
    hl.eventually (gt_mem_nhds he)] with n hn hpos ha hw hsmall
  have houter : 16 * r n = R n := by unfold r; ring
  have hinner : 4 * r n = R n / 4 := by unfold r; ring
  have h := C.disk_error j hpos hn.1 ha hw (by rw [houter]; exact hn.2)
  rw [hinner] at h
  rw [dist_comm, Real.dist_eq]
  exact h.trans_lt hsmall

theorem diskLimit_of_growth (h : C.CircleGrowth) : C.DiskLimit := by
  obtain ⟨R, M, hr, hm, hb⟩ := h
  intro j
  exact ⟨fun n => R n / 4, hr.atTop_div_const (by norm_num),
    C.disk_convergence hr hm hb j⟩

end Completion

end Secondgen.Admission.OddURH.WX05

end
