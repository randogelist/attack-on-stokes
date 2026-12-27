import MMSMPhysical.CXCore.Spine.Front
import MMSMPhysical.CXCore.Spine.Response
import MMSMPhysical.CXCore.Spine.Restart
import Mathlib.Tactic.Positivity

/-!
P03. Construct GraphFamily from finite Stokes coordinates.

A hit is only required to restrict to shorter intervals. No hypothesis
asserts that a hit extends to a physical solution beyond its endpoint.
An earlier smooth prefix gives a second hit. Uniqueness identifies them
up to every preterminal time. Finite chart cost and local restart then
exclude terminal breakdown, including breakdown exactly at the horizon.
-/

noncomputable section
open MeasureTheory BTierLeanTreeMirror MMSMQuantumExclusion
open scoped ENNReal
set_option autoImplicit false

namespace MMSMPhysical.CXCore

variable {i : MMSM.Case} {ν : MMSM.RealViscosity}

/-- The fourth power of the critical norm, with the original charge
normalization. A value of read away from the closed slab is never used. -/
def slabDensity (S : Stokes i) (h : ℝ) (x : S.B.X) (s : ℝ) : ℝ≥0∞ :=
  if hs : 0 ≤ s ∧ s < h then (charge i (S.read x ⟨s, hs.1⟩).1) ^ 2 else 0

/-- Only positive real lengths enter these fields. A nonpositive index
may be assigned the slab at length one. The restriction field concerns
the Stokes equation alone. It does not quantify over native lifetimes. -/
structure Atlas (F : Flow i ν) where
  slab : ℝ → Slab i
  cost : ∀ (h : ℝ), 0 < h → ∀ x,
    (∫⁻ s, slabDensity (slab h).stokes h x s) ≠ ∞
  shorter : ∀ (h r : ℝ), 0 < r → r ≤ h → ∀ a x, (slab h).stokes.Hit a x →
    ∃ y, (slab r).stokes.Hit a y ∧
      ∀ t : Time, t.val ≤ r → (slab r).stokes.read y t = (slab h).stokes.read x t
  encode : ∀ (a : Data i) (r : ℝ), 0 < r → ENNReal.ofReal r < F.lifetime a →
    ∃ y, (slab r).stokes.Hit a y ∧
      ∀ t : Time, t.val ≤ r → (slab r).stokes.read y t = F.state a t

namespace Atlas

variable {F : Flow i ν} (A : Atlas F)

/-- Works even when the end of the hit lies beyond the known smooth interval. -/
theorem overlap {h : ℝ} {a : Data i} {x : (A.slab h).stokes.B.X}
    (hx : (A.slab h).stokes.Hit a x) (t : Time)
    (ht : t.val < h) (hl : ENNReal.ofReal t.val < F.lifetime a) :
    (A.slab h).stokes.read x t = F.state a t := by
  obtain ⟨b, _, htb, hbl⟩ := ENNReal.lt_iff_exists_real_btwn.mp hl
  have hb : t.val < b := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.property).mp htb
  let r := min b h
  have htr : t.val < r := lt_min hb ht
  have hr : 0 < r := t.property.trans_lt htr
  have hrl : ENNReal.ofReal r < F.lifetime a :=
    (ENNReal.ofReal_le_ofReal (min_le_left b h)).trans_lt hbl
  obtain ⟨y, hy, hxy⟩ := A.shorter h r hr (min_le_right b h) a x hx
  obtain ⟨z, hz, hread⟩ := A.encode a r hr hrl
  have he : y = z := (A.slab r).stokes.unique hy hz
  exact (hxy t htr.le).symm.trans
    ((congrArg (fun w => (A.slab r).stokes.read w t) he).trans (hread t htr.le))

def chart (n : ℕ) : Stokes i := (A.slab ((n + 1 : ℕ) : ℝ)).stokes

/-- The measured physical action is bounded by the cost of the same hit.
The time cut is the one used by the original conjecture. -/
theorem finite_of_hit {n : ℕ} {a : Data i} {x : (A.chart n).B.X}
    (hx : (A.chart n).Hit a x) : F.evolution.action ν n a ≠ ∞ := by
  classical
  let h : ℝ := ((n + 1 : ℕ) : ℝ)
  have hh : 0 < h := by unfold h; positivity
  change (A.slab h).stokes.Hit a x at hx
  unfold Evolution.action
  apply ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero 3
    (ENNReal.ofReal_ne_zero_iff.mpr ν.property)))
  refine ne_top_of_le_ne_top (A.cost h hh x) (lintegral_mono ?_)
  intro s
  change (if F.evolution.active n a s then F.evolution.criticalNorm a s ^ 4 else 0) ≤
    slabDensity (A.slab h).stokes h x s
  by_cases hs : F.evolution.active n a s
  · have hs' : 0 ≤ s ∧ s < h := ⟨hs.1, hs.2.1⟩
    have read := A.overlap (h := h) hx ⟨s, hs.1⟩ hs.2.1 hs.2.2
    have hv : ((A.slab h).stokes.read x ⟨s, hs.1⟩).1 = F.velocity a s :=
      congrArg Prod.fst read
    unfold slabDensity
    simp only [if_pos hs, dif_pos hs', F.critical_fourth, hv, le_refl]
  · rw [if_neg hs]
    exact bot_le

/-- Both directions of the original project graph calibration. -/
theorem calibration (hr : CriticalRestart F) (n : ℕ) :
    CalibratesGraph F n (A.chart n) := by
  constructor
  · intro a x hx
    have h := (restart_calibrated F hr n a).mp (A.finite_of_hit (n := n) hx)
    exact extends_of_survival F h
  · intro a ha
    let h : ℝ := ((n + 1 : ℕ) : ℝ)
    have hh : 0 < h := by unfold h; positivity
    have hl : ENNReal.ofReal h < F.lifetime a := by
      unfold h
      rw [ENNReal.ofReal_natCast]
      exact ha
    exact A.encode a h hh hl

def graphs (hr : CriticalRestart F) : Graphs F where
  slab := A.chart
  calibration := A.calibration hr

end Atlas
end MMSMPhysical.CXCore
end
