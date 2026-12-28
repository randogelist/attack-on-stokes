import MMSMPhysical.TotalAction.Compact.Spine.Represent
import MMSMPhysical.TotalAction.Compact.Spine.Charge
import MMSMPhysical.TotalAction.Compact.Spine.Window
import MMSMPhysical.TotalAction.Compact.Spine.Compatibility
import MMSMPhysical.TotalAction.Transport.Spine.Tail

/-! BX46–48. The compact theorem is independent of survival. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators ENNReal
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 4000

namespace MMSMPhysical.TotalAction.Realize.R05.Compact

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {ν T k : ℝ} {e R : ℝ → ℝ} {d : ℕ} {D : Model H} {u : ℝ → H}

def Packets (D : Model H) (d : ℕ) :=
  ∀ k : ℝ, 0 < k → SpatialBounds d k (D.spec.Q k) D.B D.spec.grad

namespace Readings

/-- (114)–(115). Use the actual terminal energy. -/
def terminalData (r : Readings D d ν T u e R) (ht : 0 < T) (hk : 0 < k) :
    Moments d k (‖r.tested.u T‖ ^ 2) (R T)
      (fun i => ‖D.spec.Q k i (r.tested.u T)‖ ^ 2) := by
  change Moments d k (‖u T‖ ^ 2) (R T) (fun i => ‖D.spec.Q k i (u T)‖ ^ 2)
  rw [r.charge T ⟨ht.le,le_rfl⟩]
  exact D.spec.moments d hk (u T)

/-- (116)–(119). No eligibility or smallness assumption. -/
theorem cutoff_data (r : Readings D d ν T u e R) (p : Packets D d)
    (hd : 3 ≤ d) (hv : 0 < ν) (ht : 0 < T) (hk : 0 < k) :
    ∃ q : Cutoff r.tested d k, q.HasBottom := by
  let s := D.spec.spatial hk (p k hk) D.cancel
  let m := r.terminalData ht hk
  have hl : ∀ t, r.tested.lap t = D.spec.lap (r.tested.u t) := fun _ => rfl
  have hb : ∀ t, r.tested.transport t = D.B (r.tested.u t) (r.tested.u t) :=
    fun _ => rfl
  exact ⟨s.cutoff r.tested hd hv hk (D.spec.orth k) (D.spec.nested hk) hl hb m,
    s.hasBottom r.tested hd hv hk (D.spec.orth k) (D.spec.nested hk) hl hb m⟩

end Readings

def PathOn (D : Model H) (d : ℕ) (ν : ℝ) (τ : ℝ≥0∞) (u : ℝ → H) (e R : ℝ → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ → Readings D d ν T u e R

namespace PathOn

variable {τ : ℝ≥0∞}

theorem compact (w : PathOn D d ν τ u e R) :
    ∃ A : ℝ → ℝ, ∀ T : ℝ, 0 < T → ENNReal.ofReal T < τ →
      ∃ x : Tested H ν T e A R, x.u = u ∧ x.F = (fun t => D.force ν (u t)) ∧
        x.lap = (fun t => D.spec.lap (u t)) ∧ x.transport = (fun t => D.B (u t) (u t)) :=
  ⟨D.diss u, fun T ht hl => ⟨(w T ht hl).tested,rfl,rfl,rfl,rfl⟩⟩

theorem onRay (w : PathOn D d ν τ u e R) (hg : τ = ⊤) :
    OnRay ν e (D.diss u) R :=
  fun T ht => (w T ht (by rw [hg]; exact ENNReal.ofReal_lt_top)).tested.trace

theorem two (w : PathOn D d ν τ u e R) (hg : τ = ⊤) (hd : d = 2) :
    TwoWindows H ν e (D.diss u) R := by
  intro T ht
  have r := w T ht (by rw [hg]; exact ENNReal.ofReal_lt_top)
  exact ⟨r.tested,r.witness_two hd⟩

theorem strong (w : PathOn D d ν τ u e R) (hg : τ = ⊤)
    (hd : 3 ≤ d) (hv : 0 < ν) (p : Packets D d) :
    StrongWindows H d ν e (D.diss u) R := by
  intro T ht
  have r := w T ht (by rw [hg]; exact ENNReal.ofReal_lt_top)
  exact ⟨r.tested,fun _ => r.cutoff_data p hd hv ht (radius_pos d hv ht)⟩

theorem branches (w : PathOn D d ν τ u e R) (hg : τ = ⊤) (hv : 0 < ν) :
    ∃ A : ℝ → ℝ, OnRay ν e A R ∧
      (d = 2 → TwoWindows H ν e A R) ∧
      (3 ≤ d → Packets D d → StrongWindows H d ν e A R) :=
  ⟨D.diss u, w.onRay hg, w.two hg, fun hd p => w.strong hg hd hv p⟩

end PathOn
end MMSMPhysical.TotalAction.Realize.R05.Compact
end
