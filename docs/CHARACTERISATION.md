# Characterisation of GGH

**CH01 — GGH_H12_SIGMA_ZERO_SMALL_INCLUSION**

Required construction endpoint. B-Tier mathematical candidate suitable for a scoped A-tier construction attempt; exact native formal interfaces and verification remain pending.

The critical exact-readout class is defined using the existing GGH representatives with smooth reference centres and arbitrary critical corrections. This is distinct from the smooth quotient and the ambient trajectory Hilbert space.

```math
\LARGE\displaystyle
\begin{gathered}
\mathcal G_{\nu,T}
=\left\{a\in H_c:\exists w\in
\mathrm{GGH}_{\mathrm{rep},T}^{c},\
\pi(w)=a\right\},\\[5pt]
\mathcal G_\nu=\bigcap_{T>0}\mathcal G_{\nu,T}
\end{gathered}
```

## Small critical data inside GGH

**GGH_H12_SIGMA_ZERO_SMALL_INCLUSION** · Required construction endpoint · A-Tierable mathematical candidate; native adapters pending.

```math
\LARGE\displaystyle
\boxed{\forall\nu>0:\quad
H^{1/2}_{\sigma,0,\mathrm{small}}(\nu)
\subseteq\mathcal G_\nu}
```

On the unit three-torus the small class uses the exact strict source condition:

```math
\LARGE\displaystyle
H^{1/2}_{\sigma,0,\mathrm{small}}(\nu)
=\left\{a\in\dot H^{1/2}_{\sigma,0}(\mathbb T^3):
C_{\mathrm{NL}}\|a\|_{\dot H^{1/2}}<\nu\right\}
```

The retained SmallH12 source supplies one global ordinary solution with strong critical initial trace, positive-time smoothness, and global critical dissipation and derivative control. The new endpoint must transport that same solution into the native GGH graph and construct exact strict representatives for every finite horizon. No smaller ad hoc radius, initial-time smoothness of rough data, or universal admission is assumed.


## Native graph witness

```math
\LARGE\displaystyle
u\in C([0,\infty);\dot H^{1/2}_{\sigma,0})
\cap L^2(0,\infty;\dot H^{3/2}_{\sigma,0}),
\qquad \partial_tu\in L^2(0,\infty;\dot H^{-1/2}_{\sigma,0})
```

The source strong trace is $u(0)=a$; velocity and pressure are smooth for positive time. Restrict the same source solution to every finite horizon, identify the actual weak derivative and projected equation, and use the exact graph norm.

```math
\LARGE\displaystyle
\begin{gathered}
\delta=\nu-C_{\mathrm{NL}}\|a\|>0,\quad
B_D=\frac{\|a\|^2}{2\delta},\\
B_{\partial_t}=\frac{(\nu+C_{\mathrm{tr}}\|a\|)^2\|a\|^2}{2\delta},\\[5pt]
\boxed{\|u\|_{X_T}^2\le
\|a\|^2+\nu^{-1}
(\sqrt{B_{\partial_t}}+\nu\sqrt{B_D})^2}
\end{gathered}
```

Here the norm is the exact homogeneous periodic critical norm and $C_{\mathrm{tr}}$ is the source transport constant. The graph-bound derivation uses the source energy budgets and the isometry of $A:\dot H^{3/2}\to\dot H^{-1/2}$, not a new verification or a zero-reference gauge bound.

## Construction plan

### CH01a — Same-witness graph membership and trace

1. Consume exact SmallH12 root and the same global solution U. Identify source CriticalSobolev 1,3,−1 with the real solenoidal periodic critical triple; retain exact Fourier coefficients, zero mean and norm.
2. Identify positive-time H3/2 state and H−1/2 derivative, restrict to each (0,T), test on interior to obtain weak derivative, and retain strong H1/2 trace at 0. No classical initial derivative required.
3. A:Ḣ3/2→Ḣ−1/2 is isometric on mean-zero data. Form residual u_t+νAu∈L²Ḣ−1/2 and verify exact projected NSE at that trace; use the explicit source budgets for graph bound.

### CH01b — Periodic critical native response and smooth-reference calibration

1. Realize Stokes inverse for every trace/forcing pair via scalar Fourier ODEs, uniform energy estimates and completion (periodic M4.1); calibrate any inhomogeneous graph using norm equivalence and exact coefficient map.
2. Prove mixed periodic product ||B(v,w)||_{Ḣ−1/2}≤C||v||_{Ḣ1}||w||_{Ḣ1} by H1→L6, H1/2→L3, L² derivative, Holder pairing and Leray; extend by density. Interpolate X_T→L⁴Ḣ1 and construct signed symmetric Q.
3. Build finite causal cells with small diagonal action and two-sided response at the known solution; smooth reference density by Fourier truncation and time approximation; inverse stability. Only this periodic scope of M4.2/M4.5 is needed.

### CH01c — Exact strict representative and all-horizon inclusion

1. For known graph hit choose smooth v close to u with controlled two-sided R_v, beta_v and beta_v||u−v||<1/8; use exact quadratic remainder and existing representation approximation.
2. Choose correction ξ=a−trace(v), obtain the existing strict GGHRegularRepresentative at exact readout a. Do not replace original source ball by a smaller zero-reference contraction radius.
3. Use one global U and all finite restrictions. For smooth a only, identify corresponding smooth quotient when calibrated; recovery of the original safe-high-s graph at t=0 is a separate smooth-data adapter.

## Historical source evidence

[SmallH12 exact audit at tested source 572fd9ee](https://github.com/randogelist/Methboke/blob/fb78468d9a9e3b6586b06b3461d485a4127a37e3/audits/fdsn-r3-572fd9ee-accepted/audit_logs/SmallH12.log) · [Historical run 44848985720](https://github.com/randogelist/Methboke/actions/runs/44848985720). The original strict smallness remains in the audited theorem. The recorded Lean 4.33.0 and Mathlib revision match the GGH candidate environment; no new dependency adoption or compiler run.

- [Material/_vendor/SingularClosure/NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL.lean](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL.lean) — Same global witness U, actual LH uniqueness, positive-time smoothness, L²H3/2 and L²H−1/2 time derivative with budgets.
  - `SingularClosure.NSE_H12_SIGMA_ZERO_SMALL_UNCONDITIONAL`
- [Material/_vendor/SingularClosure/SmallDataRoot.lean](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/SmallDataRoot.lean) — Actual critical global solution, original strict viscosity-scaled ball and positive universal constant.
  - `SingularClosure.SMALL_DATA_CRITICAL_REGULARITY`
  - `SingularClosure.NSE_H12_SIGMA_ZERO_SMALL_REGULARITY`
  - `SingularClosure.NSE_H12_SIGMA_ZERO_SMALL_UNIVERSAL_CONSTANT`
- [Material/_vendor/SingularClosure/CriticalRegularityContracts.lean](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalRegularityContracts.lean) — Exact reality, solenoidality, mean-zero, strong critical trace, coefficient agreement and norm bound.
  - `SingularClosure.CriticalSigmaZero`
  - `SingularClosure.CriticalRegularSolution`
- [Material/_vendor/SingularClosure/CriticalSpaces.lean](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSpaces.lean) — Weighted half-order Fourier space and isometry; physical frequency weight on nonzero modes.
  - `SingularClosure.criticalFrequencyWeight`
  - `SingularClosure.CriticalSobolev`
  - `SingularClosure.criticalSobolevRepr`
  - `SingularClosure.criticalSobolev_norm_sq`
- [Material/_vendor/SingularClosure/CriticalGlobalEnergyClass.lean](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalGlobalEnergyClass.lean) — Identify H3/2 and H−1/2 derivative fields with the same solution.
  - `SingularClosure.CriticalPositiveSobolevFlow.threeHalfState_coeff`
  - `SingularClosure.CriticalPositiveSobolevFlow.threeHalfState_physical_coeff`
  - `SingularClosure.CriticalPositiveSobolevFlow.negativeHalfDerivative_coeff`
- [Material/_vendor/SingularClosure/CriticalPositiveFlow.lean](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalPositiveFlow.lean) — Actual physical pressure equation and smooth solenoidal readout for t>0.
  - `SingularClosure.CriticalPositiveSobolevFlow.physical_equation`
  - `SingularClosure.CriticalPositiveSobolevFlow.velocity_smoothSigmaZero`
- [Material/_vendor/SingularClosure/CriticalUniformBounds.lean](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalUniformBounds.lean) — Explicit global bounds with the original strict margin.
  - `SingularClosure.criticalDissipationBudget`
  - `SingularClosure.criticalTimeDerivativeBudget`
- [Material/_vendor/SingularClosure/CriticalSobolev.lean](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalSobolev.lean) — Finite Fourier H1/2 to L3 embedding; extend by density, pair with periodic H1 to L6 and L² derivative.
  - `SingularClosure.FINITE_CRITICAL_HHALF_L3`
- [Material/_vendor/SingularClosure/CriticalNonlinear.lean](https://github.com/randogelist/Methboke/blob/572fd9ee69a6b641f435cbfb2ef74e034809c583/Material/_vendor/SingularClosure/CriticalNonlinear.lean) — Existing nonlinear energy estimates; not themselves the required mixed bilinear bound.
  - `SingularClosure.FINITE_CRITICAL_NONLINEAR_BOUND`
  - `SingularClosure.FINITE_CRITICAL_DERIVATIVE_L3`
- [Spine/M07/RegularRepresentation.lean](https://github.com/randogelist/attack-on-stokes/blob/bf74ecb0636edbbbac47e8626a85629649b7c3ab/Spine/M07/RegularRepresentation.lean) — Historical abstract support. R01/R02 work evidence and later compile-only helpers remain distinct; native calibration is not supplied.
  - `AttackOnStokes.GGH_REGULAR_REPRESENTATION_SOUND`
  - `AttackOnStokes.GGH_REFERENCE_APPROXIMATION_OF_INVERSE_DENSITY`
  - `AttackOnStokes.GGH_REGULAR_REPRESENTATION_SURJ_OF_INVERSE_DENSITY`
  - `AttackOnStokes.GGH_LINEARIZED_INVERSE_OF_ORTHOGONAL_CUTS`

## Acceptance boundary

Actual exact Lean theorem in calibrated native periodic critical GGH, with original strict radius and same-datum representatives on every finite horizon. No added regularity, response, atlas or coverage premise at the final endpoint. Exact type, import policy, authorized Netcup verification and final certification remain pending.

- Only global ordinary NSE regularity is proved without a GGH representative.
- Only the ambient Hilbert trace or a smooth quotient is used for rough data.
- Smallness constant or strict inequality is changed without a proved matching equivalence.
- Source scopes or abstract inverse/density assumptions remain as extra hypotheses in final theorem.
- Claiming equality of GGH and the small ball, global all-data coverage, or new A-tier evidence.

The small ball is not asserted to exhaust GGH. For smooth small data the representation can also be restricted to the smooth quotient once that quotient is calibrated; no rough initial datum is claimed to be smooth. CH01 does not change the project goal or require either terminal conjecture.

[Machine-readable construction register](../endpoints/GGH_CHARACTERISATION.json)
