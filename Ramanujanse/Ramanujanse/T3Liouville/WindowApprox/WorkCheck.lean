import Ramanujanse.T3Liouville.WindowApprox.main

/-! Public interfaces for the native worker. -/
namespace T3Liouville

#check @WA.taylor_bound
#check @WA.polynomial_window
#check @WA.fourier
#check @WA.orbit
#check @WINDOW_APPROX
#check @EVALUATION_NORM_EQ_TOTAL_ACTION_NATIVE
#check @CX_LIOUVILLE_IFF_UNIFORM_ACTION_NATIVE
#check @NSE_B_OF_CX_LIOUVILLE_ALONE
#check @SCB_NOT_CX_LIOUVILLE_NATIVE
#check @CX_LIOUVILLE_IFF_NSE_B_OF_RESTART

/-- Check the forward statement with the two abbreviations unfolded. -/
example (ν : ℝ) (hν : 0 < ν) (hc : (native ν).Estimate ν) :
    ∀ a : SingularClosure.Field, SingularClosure.SmoothSigmaZero a →
      ∃ (U : SingularClosure.Velocity) (P : SingularClosure.Pressure),
        SingularClosure.GlobalSmoothNSE ν a U P :=
  NSE_B_OF_CX_LIOUVILLE_ALONE hν hc

end T3Liouville
