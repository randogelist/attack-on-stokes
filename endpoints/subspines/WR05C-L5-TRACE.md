# WR05C-L5-TRACE · Strong trace for the native Hilbert triple

**B-Tier status.** Derived on the registered inputs.

**Target.** Every trajectory with u in L²H^(s+1) and weak u′ in L²H^(s−1) has a unique C([0,T];H^s) representative, for either concrete realization of the scale.

**Hypotheses.** Use the common spectral triple with m≥1 and ν,T>0. The input trajectory and derivative are given without a PDE solution.

**Bridge inputs.** `WR05C-L1`.

### S1

**Each bounded spectral cutoff of an intersection trajectory has an absolutely continuous H^s representative.**

For u∈L²H^(s+1) with weak u′∈L²H^(s−1), P_Ru has weak derivative P_Ru′. On the bounded band all three norms are equivalent. After subtracting the Bochner primitive of P_Ru′, each scalar pairing has zero distributional derivative and is constant. A countable dense family of pairings identifies one constant vector.

### S2

**The band estimates control the entire closed time interval.**

For z=(P_R−P_S)u one has d‖z‖_s²/dt=2 Re⟨z′,mz⟩_(s−1). Integrate between t and any base time, average that time over [0,T], and apply Cauchy–Schwarz to obtain sup_t‖z(t)‖_s²≤T⁻¹‖z‖²_(L²H^s)+2‖z′‖_(L²H^(s−1))‖z‖_(L²H^(s+1)).

Uses [S1](#s1).

### S3

**The limit is the unique continuous representative and evaluation is bounded.**

The right side tends to zero by weighted spectral tail convergence and m≥1. Uniform limits of P_Ru give a continuous H^s-valued curve. Convergence also in L²H^s identifies it with u a.e. Two continuous representatives agreeing a.e. agree everywhere. The same bound with a single cutoff and passage to the limit bounds endpoint evaluation.

Uses [S2](#s2).

**Scope of the conclusion.** This constructs traces for arbitrary intersection trajectories before a Stokes equation or inverse has been imposed. The factor T⁻¹ requires T>0.

[Registered assignment](https://github.com/randogelist/attack-on-stokes/blob/057d76e9dd64511f79dba0885e917434f01d892b/parallel-bridge-workflow/stage_2/WR05C-L5-TRACE.txt) · [integral_comp_comm](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/Bochner/ContinuousLinearMap.lean#L69) · [tendsto_integral_of_dominated_convergence](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Integral/DominatedConvergence.lean#L57)
