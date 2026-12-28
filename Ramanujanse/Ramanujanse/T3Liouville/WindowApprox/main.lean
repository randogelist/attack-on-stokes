import Ramanujanse.T3Liouville.WindowApprox.Spine.NativeWindow

/-! Native finite-window approximation and the forward implication.
The only extra proposition in the forward theorem is the static CX.
The reverse implication still has the compactness and joint-limit inputs. -/
noncomputable section
set_option autoImplicit false
open SingularClosure MethbokeAddon.EhrenfestObstruction

namespace T3Liouville

variable {ν : ℝ}

/-- Uniform over the energy ball at each fixed cutoff and finite horizon. -/
theorem WINDOW_APPROX (hν : 0 < ν) : WindowApprox ν hν :=
  WA.native_window ν hν

theorem EVALUATION_NORM_EQ_TOTAL_ACTION_NATIVE (hν : 0 < ν)
    (a : SmoothDatum) (n : ℕ) {R : ℝ} (hR : 0 < R)
    (hx : (native ν).ball0 n R (state ν hν a n 0)) :
    evaluationNorm ν n R (state ν hν a n 0) = totalAction ν hν a n :=
  EVALUATION_NORM_EQ_TOTAL_ACTION (WINDOW_APPROX hν) a n hR hx

theorem CX_LIOUVILLE_IFF_UNIFORM_ACTION_NATIVE (hν : 0 < ν) :
    CX_LIOUVILLE ν ↔ UniformAction ν hν :=
  CX_LIOUVILLE_IFF_UNIFORM_ACTION hν (WINDOW_APPROX hν)

/-- Forward periodic regularity with only the operator estimate assumed. -/
theorem NSE_B_OF_CX_LIOUVILLE_ALONE (hν : 0 < ν) (hc : CX_LIOUVILLE ν) :
    NSE_B ν :=
  NSE_B_OF_CX_LIOUVILLE hν (WINDOW_APPROX hν) hc

theorem SCB_NOT_CX_LIOUVILLE_NATIVE (hν : 0 < ν) (hs : StoppedCommutatorBound ν) :
    ¬ CX_LIOUVILLE ν :=
  SCB_NOT_CX_LIOUVILLE hν (WINDOW_APPROX hν) hs

theorem CX_LIOUVILLE_IFF_NSE_B_OF_RESTART (hν : 0 < ν)
    {H : Type} [TopologicalSpace H]
    (P : ∀ R : ℝ, 0 < R → CompactRestart ν hν R H)
    (hjoint : NSE_B ν → ∀ R : ℝ, ∀ hR : 0 < R, (P R hR).Joint) :
    CX_LIOUVILLE ν ↔ NSE_B ν :=
  ⟨NSE_B_OF_CX_LIOUVILLE_ALONE hν, CX_LIOUVILLE_OF_NSE_B hν P hjoint⟩

end T3Liouville
end
