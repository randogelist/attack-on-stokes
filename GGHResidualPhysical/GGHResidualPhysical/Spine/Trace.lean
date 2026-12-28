import GGHResidualPhysical.Spine.Input

noncomputable section
namespace GGHResidualPhysical
open GGHResidualCH GGHResidualCH.Window Set MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

/-- BX06. Clamping fixes both exterior germs. Only length and trace carry data. -/
@[ext] structure Trace (H : Type) [NormedAddCommGroup H] where
  b : ℝ
  pos : 0 < b
  u : ℝ → H
  cont : Continuous u
  clamp : ∀ x, u (max 0 (min x b)) = u x

variable {S H W Z : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

namespace Trace

def cut (v : Trace H) {t : ℝ} (ht : 0 < t) : Trace H where
  b := t
  pos := ht
  u x := v.u (max 0 (min x t))
  cont := v.cont.comp (by fun_prop)
  clamp x := by
    have h : max 0 (min x t) ≤ t := max_le ht.le (min_le_right _ _)
    rw [min_eq_left h, max_eq_right (le_max_left (0:ℝ) (min x t))]

theorem cut_eq (v : Trace H) {t : ℝ} (ht : 0 < t) : EqOn (v.cut ht).u v.u (Icc 0 t) := by
  intro x hx
  change v.u (max 0 (min x t)) = v.u x
  rw [min_eq_left hx.2, max_eq_right hx.1]

theorem ext_window {v w : Trace H} (he : v.b = w.b) (h : EqOn v.u w.u (Icc 0 v.b)) :
    v = w := by
  refine Trace.ext he (funext fun x => ?_)
  calc
    v.u x = v.u (max 0 (min x v.b)) := (v.clamp x).symm
    _ = w.u (max 0 (min x v.b)) := h ⟨le_max_left _ _, max_le v.pos.le (min_le_right _ _)⟩
    _ = w.u x := by rw [he, w.clamp]

def Y (v : Trace H) (x : ℝ) : ℝ := ‖v.u x‖ ^ 2
def gap (v w : Trace H) (x : ℝ) : ℝ := ‖w.u x - v.u x‖ ^ 2
theorem contY (v : Trace H) : Continuous v.Y := v.cont.norm.pow 2
theorem contGap (v w : Trace H) : Continuous (v.gap w) := (w.cont.sub v.cont).norm.pow 2

def topVal (b : ℝ) (f : ℝ → ℝ) := sSup (f '' Icc 0 b)

theorem at_top {f : ℝ → ℝ} (hf : Continuous f) {b x : ℝ} (hx : x ∈ Icc 0 b) :
    f x ≤ topVal b f :=
  le_csSup (isCompact_Icc.image hf).bddAbove ⟨x, hx, rfl⟩

theorem top_le {f : ℝ → ℝ} {b k : ℝ} (hb : 0 ≤ b) (h : ∀ x ∈ Icc 0 b, f x ≤ k) :
    topVal b f ≤ k :=
  csSup_le ⟨f 0, 0, ⟨le_rfl, hb⟩, rfl⟩ (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

def peak (v : Trace H) := topVal v.b v.Y
def err (v w : Trace H) := topVal (min v.b w.b) (v.gap w)
def energy (v : Trace H) := ∫ x in (0:ℝ)..v.b, v.Y x

theorem energy_nonneg (v : Trace H) : 0 ≤ v.energy :=
  intervalIntegral.integral_nonneg v.pos.le (fun _ _ => sq_nonneg _)

theorem y_le (v : Trace H) {x : ℝ} (hx : x ∈ Icc 0 v.b) : v.Y x ≤ v.peak :=
  at_top v.contY hx

theorem gap_le (v w : Trace H) {x : ℝ} (hx : x ∈ Icc 0 (min v.b w.b)) :
    v.gap w x ≤ v.err w := at_top (v.contGap w) hx

theorem close_bound (v w : Trace H) (x : ℝ) (h : v.gap w x ≤ 1) :
    w.Y x ≤ 2 * v.Y x + 2 := by
  have he : ‖w.u x‖ ≤ ‖w.u x - v.u x‖ + ‖v.u x‖ := norm_le_norm_sub_add _ _
  unfold Y
  unfold gap at h
  nlinarith only [h, sq_nonneg (‖w.u x - v.u x‖ - ‖v.u x‖), pow_le_pow_left₀ (norm_nonneg _) he 2]

end Trace

/-- BX01. Scales are supplied as actual normed spaces and operators. -/
structure Scale (S H W Z : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] where
  ν : ℝ
  positive : 0 < ν
  data : S → H
  incl : H →L[ℝ] Z
  emb : Function.Injective incl
  D : W →L[ℝ] Z
  inj : Function.Injective D
  A : W →L[ℝ] Z
  B : W →L[ℝ] W →L[ℝ] Z
  χ : H → ℝ
  χcont : Continuous χ
  χbound : ∀ u, |χ u| ≤ ‖u‖
  χdiff : ∀ u v, |χ u - χ v| ≤ ‖u - v‖

namespace Scale
variable (X : Scale S H W Z)

def graph := momentumGraph X.ν X.D X.A X.B

open Classical in
def high (u : H) : W := if h : ∃ w, X.D w = X.incl u then h.choose else 0

theorem recover {u : H} {w : W} (h : X.D w = X.incl u) : X.high u = w := by
  have e : ∃ z, X.D z = X.incl u := ⟨w, h⟩
  rw [high, dif_pos e]
  exact X.inj (e.choose_spec.trans h.symm)

/-- BX03. Integral formulation of the strong trace space. The witnesses do
not enter trace equality. No equation or terminal condition occurs here. -/
def Strong (t : ℝ) (v : Trace H) : Prop :=
  ∃ (d : ℝ → Z) (w : ℝ → W), MemLp d 2 (volume.restrict (Ioc 0 t)) ∧
    MemLp w 2 (volume.restrict (Ioc 0 t)) ∧
    (∀ᵐ x ∂volume.restrict (Ioc 0 t), X.D (w x) = X.incl (v.u x)) ∧
    ∀ x ∈ Icc 0 t, X.incl (v.u x) = X.incl (v.u 0) + ∫ y in (0:ℝ)..x, d y

def chart : Chart S (Trace H) W Z where
  eligible t v := v.b = t ∧ X.Strong t v
  embed a := X.incl (X.data a)
  state v x := X.incl (v.u x)
  high v x := X.high (v.u x)
  critical v x := X.χ (v.u x)

def action (v : Trace H) := X.chart.cost X.ν v.b v
def base (a : S) := Real.log (1 + ‖X.data a‖ ^ 2)
def Lift (a : S) (n : ℕ) (t : ℝ) (i : Option (ℝ → Z)) (v : Trace H) : Prop :=
  0 < t ∧ t ≤ horizon n ∧ X.chart.solves X.graph a n t (clean i) v

variable {X} {a : S} {n : ℕ} {t : ℝ} {i : Option (ℝ → Z)} {v : Trace H}
theorem Lift.tag (h : X.Lift a n t i v) : v.b = t := h.2.2.1.1
theorem Lift.initial (h : X.Lift a n t i v) : v.u 0 = X.data a := X.emb h.2.2.2.1
end Scale
end GGHResidualPhysical
end
