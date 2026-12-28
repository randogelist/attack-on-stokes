import Ramanujanse.T3Liouville.Restart.Spine.Joint

/-! Positive viscosity is the only external assumption of the equivalence.
The restart space is the concrete periodic Fourier H¹ space. -/
noncomputable section
set_option autoImplicit false
open SingularClosure MethbokeAddon.EhrenfestObstruction

namespace T3Liouville

variable {ν : ℝ}

/-- R08 chooses one realization per radius before assuming NSE_B. -/
def nativeRestart (ν : ℝ) (hν : 0 < ν) (R : ℝ) (hR : 0 < R) :
    CompactRestart ν hν R (TorusSobolev 1) :=
  Classical.choose (R89.compact_restart ν hν R hR)

theorem R08_COMPACT_RESTART (hν : 0 < ν) (R : ℝ) (hR : 0 < R) :
    R89.Realized (nativeRestart ν hν R hR) :=
  Classical.choose_spec (R89.compact_restart ν hν R hR)

/-- R09 concerns the very same realization, including its project map. -/
theorem R09_JOINT (hν : 0 < ν) (hnse : NSE_B ν) (R : ℝ) (hR : 0 < R) :
    (nativeRestart ν hν R hR).Joint :=
  R89.joint_of_realized _ (R08_COMPACT_RESTART hν R hR) hnse

theorem UNIFORM_ACTION_OF_NSE_B_NATIVE (hν : 0 < ν) (hnse : NSE_B ν) :
    UniformAction ν hν :=
  uniform_of_compact_restart (nativeRestart ν hν) (R09_JOINT hν hnse)

theorem CX_LIOUVILLE_OF_NSE_B_ALONE (hν : 0 < ν) (hnse : NSE_B ν) :
    CX_LIOUVILLE ν :=
  estimate_of_uniform_action (UNIFORM_ACTION_OF_NSE_B_NATIVE hν hnse)

/-- Full fixed-viscosity equivalence with the native smooth periodic statement. -/
theorem CX_LIOUVILLE_IFF_NSE_B_NATIVE (hν : 0 < ν) :
    CX_LIOUVILLE ν ↔ NSE_B ν :=
  CX_LIOUVILLE_IFF_NSE_B_OF_RESTART hν (nativeRestart ν hν) (R09_JOINT hν)

end T3Liouville
end
