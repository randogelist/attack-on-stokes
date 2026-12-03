# Mejor Fourierman local evidence

> **Historical journal, 2–3 December 2026.** The entries below record local WSL Leaner work through commit `31ff6ad`. Each status statement refers to the revision under discussion. Build-log paths refer to the original runner. The final entry's source hash matches the committed `FouriermanPointwiseEndpoint.lean`.
>
> See the [Fourierman dossier](Weak_Fourierman_B.txt) and the [frontier register](../endpoints/MAIN_FRONTIER.json) for the tracked endpoint and its status.

The target is the same-trajectory `Weak_Fourierman_B` extension on the torus and whole space in each finite dimension d ≥ 2. The public README row remains open.

## Verified baseline

The retained native WSL Leaner probe at source revision `4a8238de0ea6ab5808a249b7f8286ccd906f99a9` checked the historical periodic 3D theorem and the finite-cap overlap and gluing declarations. The probe exited zero and emitted `PASS Fourierman-T3`.

- Probe and output under `/var/tmp/mejor-native-4a8238d/Fourierman-T3.lean` and `/var/tmp/mejor-native-4a8238d/Fourierman-T3.log`.
- The same run passed the historical QFB check, with a separate successful check of QFB bridge steps under `/var/tmp/mejor-native-4a8238d`.

## Open proof obligations

- **Torus**. Supply the homogeneous Fourier-to-Serrin estimate at order (d−1)/2, physical continuation at (4, 2d), and compatible overlap with the dimensional periodic QFB tail. Recover the exact 3D normalization and cutoff.
- **Whole space**. Supply the homogeneous estimate for the finite-energy representative, the physical continuation and pressure gauge, and same-trajectory overlap with the dimensional whole-space tail.
- **Shared QFB dependency**. In d ≥ 5 the critical data order d/2−1 exceeds one. A global Leray–Hopf energy budget gives time-integrated H¹ control, so the 3D safe H¹ restart argument requires a new high-frequency estimate to obtain a critical restart in these dimensions. The extension requires a finite cutoff for the appropriate QFB statement in each domain, with a matched trace and same-path agreement.

Sources on the registered base `04fb5bf002ea954c6b686cb7abb24e1fd8ddb919` include `B-Tier-Mejor/Weak_Fourierman_B.txt`, `endpoints/MAIN_FRONTIER.json`, and `endpoints/subspines/D3-QFB.md`.


## Four-dimensional restart from the energy inequality

This is a proof of the time-selection step for both domains, conditional
on the native four-dimensional weak-solution contract. Use physical
derivative normalization, so the homogeneous critical norm is
`‖u‖_{Ḣ¹} = ‖∇u‖₂`. Let `ε > 0` be the native small-data
threshold in that normalization, for the fixed viscosity and domain.

For initial energy `E₀ = ‖a‖₂² > 0`, the Leray–Hopf inequality bounds
`∫₀^T ‖∇u(t)‖₂² dt ≤ E₀/(2ν)` on every finite interval.
Choose `T = E₀/(νε²)`. Markov's inequality bounds the measure of
times in `(0,T)` with `‖∇u(t)‖₂ ≥ ε` by `T/2`. Thus the times
with a strictly subthreshold norm form a set of positive measure.
Intersect with the full-measure set of admissible restart times to
obtain a positive time before T with both properties. For zero initial
energy the energy inequality gives zero velocity and the cutoff is zero.

To turn this into an every-path QFB statement in d=4, instantiate the
native small-data theorem on the actual restart trace, use weak–strong
uniqueness to identify that future with the original weak path, and
recover its normalized pressure. The time-selection estimate alone
does not discharge those inputs.

For d≥5 there is a concrete obstruction to substituting this estimate
at the larger critical order. On the unit torus the divergence-free
fields `u_N(x) = N⁻¹ sin(2πNx₁)e₂` have uniformly bounded H¹ norms
but their homogeneous critical norms grow like `N^(d/2−2)`. On
whole space, for a nonzero solenoidal Schwartz field `u`, set
`u_N(x) = N^(d/2−1) u(Nx)`. Its gradient L² norm is fixed, its L²
norm is O(N⁻¹), and its homogeneous critical norm has the same growth.
Consequently energy and H¹ control alone cannot supply the d≥5
critical restart by this argument.


## Native QFB dependency check

The WSL Leaner build log `/var/tmp/qfb-dimensional-native/03-PO07.log`
records a successful build of `PriorityBasePO07.DimensionalTail` and
`PriorityBasePO07`. The built DimensionalTail source matches the QFB
worktree byte for byte.

For d=4 and E₀ > 0, instantiate `PriorityBase.QFB.uniform_tail_of_integral_budget`
with cost `‖∇u(t)‖₂²`, threshold `ε²`, and cutoff `E₀/(νε²)`.
Here `Good` is the full-measure set of genuine restart traces. The
energy inequality gives the strict integral bound since
`E₀/(2ν) < ε² · E₀/(νε²)`. This leaves the native small-data restart
and weak–strong identification as the specific inputs to `hcontinue`.
This dependency build checks the generic time-selection result. The
physical four-dimensional instantiation and Fourierman extension remain open.


## Direct four-dimensional Fourierman route

The existing source `ModifiedNSE.SingleWindow.lifetime_top_iff_budget_cutoff`
contains the preterminal version of the restart argument. At d=4, set the
cost to squared homogeneous H¹ norm, B to E₀/(2ν), and r to ε². On each
preterminal interval the physical energy identity gives the budget. A
small-data restart from an eligible trace identifies with the same front
by local uniqueness, so it forces infinite lifetime. The lemma then
needs the front to survive strictly past B/r. The Fourier-to-Serrin
estimate gives exactly that when the Fourier budget on the initial
window is finite and the observation cutoff is at least B/r. This can
establish the d=4 Fourierman implication using the physical classical
front directly once the native restart and pressure recovery are proved.
The separately registered every-path QFB statement still requires the
weak–strong comparison for arbitrary eligible weak paths.

The private Leaner job 143626395062 passed `+NSE.CriticalBalance:leanArts`
on runner Leaner-04 at source revision `04fb5bf002ea954c6b686cb7abb24e1fd8ddb919`.
The target checks finite modal balance under its modal equation and
primitive hypotheses. It supplies no physical Serrin continuation theorem.


## Whole-space pressure gauge

`PressureOverlap.lean` proves `pointNormalizedPressure_eq`. Equal spatial Fréchet derivatives give equality after subtracting the pressure value at a common basepoint. Native Lean 4.33.0 checked it with `propext`, `Classical.choice`, and `Quot.sound`. In a jointly smooth overlap the subtracted value is smooth in time. The native momentum equation and same-path velocity agreement still need to establish the derivative equality.


## Lean evidence from the local Fourierman branch

At local commit `f4b10d5`, native Lean 4.33.0 checked the committed `PriorityIdentities.FouriermanWholeSpace` source against the retained CanonicalIdentities dependencies. The endpoint and budget lemmas report only `propext`, `Classical.choice`, and `Quot.sound`. The direct Lean check was followed by a successful isolated Lake build of `+PriorityIdentities.FouriermanWholeSpace:leanArts` on native Leaner. Lake exited zero and emitted `FouriermanWholeSpace.olean`. The log is at `/tmp/mejor-fourierman-lake-_4dwtxzt/build.log`.

The checked periodic 3D specialization is in `e2415c1`. The whole-space 3D work identifies the native Fourier integral with squared enstrophy up to the exact normalization, transfers the budget to L⁴ in time and L⁶ in space for the classical front represented by native H¹ states, and excludes a finite Fourier budget if a positive quantitative enstrophy restart bound holds. The native restart estimate and matched QFB tail remain proof obligations. The Fourierman goal for both domains and every finite dimension remains open.

At base `04fb5bf002ea954c6b686cb7abb24e1fd8ddb919`, private run `46927494073` passed the PO07 prerequisite in job `143626395108` and the modal balance in job `143626395062`. The periodic baseline rerun in job `143626395123` was still running when this entry was recorded.


## Whole-space projected heat at e9d750c

All three native prerequisite jobs in run 46927494073 passed on the registered base. Leaner-03 checked the periodic Weak Fourierman baseline, Leaner-04 checked CriticalBalance, and Leaner-05 checked PO07.

Leaner-02 built the committed whole-space target with Lake on the pinned foundation. Both the committed source and staged source had SHA-256 ca57fc7c815febf15d18d6a30525b7d5e6f4ea05a5b8282773b2ef34740bdaf8. The log at /tmp/mejor-fourierman-lake-_4dwtxzt/e9d750c-native-build.log ends in a successful build. The native projected heat estimate reports propext, Classical.choice and Quot.sound.

At positive half-lag r, the full-lag native Leray-projected heat operator sends common integrable, square-integrable forcing into physical H1 with norm bounded by the L^(3/2) forcing norm times C (r^(-1/4) + sqrt(2) pi r^(-3/4)). The Gaussian construction also provides this bound on measurable L^(3/2) data. A continuous forcing operator on all L^(3/2) classes, the nonlinear H1 restart and agreement with the original whole-space trajectory are still open.

## Fourier restart strategy

The registered Fourierman bridges take the finite every-path QFB cutoff from D3-QFB on the same domain. To close the conditional continuation step, use the actual budget on the front. Write A(t) = sqrt(Q(t)), so its time cost is A(t)^4. For a restart slice a, use the norm sup_{0<s<=h} s^(1/4) ||Fourier u(s)||_1, with elapsed time s measured from that slice.

On Euclidean space, Cauchy-Schwarz pairs the initial Fourier budget with the square-integrable heat weight. Its squared integral has radial integrand exp(-b r^2), since the factor r^(d-1) in polar volume cancels the inverse budget weight. The native lemma fourierman_heat_radial_mass proves integrability and its exact mass for every nontrivial finite dimensional real normed space with Haar measure. This predicts a linear contribution bounded by C_d nu^(-1/4) A. On the unit torus the parallel discrete estimate follows on paper by grouping nonzero lattice points by their sup norm n. Each shell contains at most C_d n^(d-1) points, and the remaining Gaussian sum is bounded by the half-line Gaussian integral. A native lattice proof and the native Fourier L1 linear bound remain to be supplied.

Frequency convolution in L1 and the heat-divergence multiplier give a proposed bilinear bound C_d nu^(-1/2) h^(1/4), since the integral of (s-r)^(-1/2) r^(-1/2) from zero to s is pi. The resulting target lifespan for Q>0 is c_d nu^3 / Q^2. The zero slice uses uniqueness. A native fixed point, finite-energy trace, agreement with the actual smooth momentum solution and pressure gauge, and same-path QFB identification remain obligations. No full-dimensional pass is inferred from this computation.

## Fourier restart estimates at dc37b13

The registered native Leaner-02 worker built PriorityIdentities.FouriermanLattice, PriorityIdentities.FouriermanWholeSpace and PriorityIdentities.FouriermanHeat together. The log is /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-heat-c110fac-build.log.

10ba22f proves the finite-dimensional periodic shell bound, summability of the lattice heat weight, and the mean-zero Fourier L1 linear estimate from the dimensional budget. 162b541 proves its continuous-frequency counterpart for finite-dimensional Haar measure. dc37b13 proves the common projected convolution estimate and the time-integrated bilinear estimate for jointly measurable Fourier representatives on an additive frequency group with sigma-finite (or s-finite) invariant measure. Inputs with Fourier L1 bounds M r^(-1/4) and N r^(-1/4) yield an L1 output at time t of norm at most pi M N / sqrt(nu). The two singular factors of the time kernel have exactly pi mass. These results still require a complete trajectory space and a fixed point there, recovery of the native physical front and pressure, and identification with the same QFB trajectory.

## Fourier mild restart on each frequency domain

At 06cdd98 the projected convolution descends to a bounded complex bilinear map on Fourier L1 classes and varies continuously in positive lag. The Duhamel map acts on the complete space of bounded continuous paths on (0,h] with state t^(1/4) times the Fourier amplitude. A verified contraction gives uniqueness in the radius-2M ball.

At 4c0925f both domain theorems supply the actual free heat path from the initial Fourier amplitude, using the wavevector 2 pi xi. The assumptions are measurability and finite weighted slice energy on Euclidean space, and the zero-mode condition and summable weighted energy on the torus. For positive domain constant C, viscosity nu and slice budget Q the chosen horizon is exactly nu^3 / (128 pi^3 C^2 Q^2). The zero slice has a positive horizon as well. This establishes local existence for the weighted integral equation. Identification of a solution with the native physical front, its regularity and normalized pressure, and identification with the same QFB trajectory are outstanding.

Leaner-02 built +PriorityIdentities.FouriermanRestart:leanArts with the pinned dependencies. The committed and built file had SHA-256 af30421cff1c99712e62b1a5876acf08a18b51fafc86b6f090132670b014cdf2. The build log is /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-restart-af30421-build.log. A fresh import of the resulting module reported propext, Classical.choice and Quot.sound for fourierman_periodic_restart, fourierman_euclidean_restart and fourierman_restart_time_eq.

## Elapsed-time Fourier overlap

Local commit 5e4a714 proves fourierman_mild_iff_elapsed and fourierman_eq_on_mild_overlap. On any shorter initial interval satisfying the contraction bound, a second Fourier path in the same ball with the same free heat data and elapsed-time Duhamel equation agrees with the restart throughout the interval. Applying this comparison to the native classical velocity still requires its Fourier-transformed equation and bounds. Positive-time reconstruction of a classical continuation, normalized pressure and identification with the prescribed QFB trajectory remain open.

Leaner-02 built +PriorityIdentities.FouriermanRestart:leanArts from source SHA-256 4b2595d1e1c1cc31d6009c4b636262d8a97b354a895e49c1ccdb7dea6cd7cd88. The log is /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-elapsed-4b2595d-build.log. All three new axiom reports contain propext, Classical.choice and Quot.sound.

## Euclidean physical convection

Local commit 1070440 identifies the measured bilinear restart convection with the heat-filtered Leray projection of the Fourier transform of the actual spatial flux divergence in every Euclidean dimension. The inputs are C¹ finite-energy velocities with square-integrable gradients and integrable Plancherel amplitudes. Square integrability of the velocities and gradients gives integrability of all flux rows and their derivatives. The proof uses the supplied physical representatives for differentiation, proves the product/convolution identity almost everywhere, and recovers the 2π derivative factor.

Native Leaner-02 built +PriorityIdentities.FouriermanEuclideanFlux:leanArts with the pinned dependencies. SHA-256 f5533b83b07ed02c9170a3ebc12ccec281480aa94f27653fe1162023715322b0. Log /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-euclidean-flux-f5533b8-build.log. All three printed theorem closures contain propext, Classical.choice and Quot.sound. Outstanding applications include the time-integrated physical momentum equation with pressure elimination, the periodic analogue, positive-time classical reconstruction and agreement with the prescribed QFB path.

## Periodic classical momentum and the Fourier restart

Commit 2e1ae66 derives the actual periodic Duhamel formula mode by mode in every finite dimension from the physical unforced momentum equation. It uses normalized Haar Fourier coefficients on the unit torus, physical coordinate derivatives, zero divergence, and a compact interval with velocity differentiable in the uniform norm, continuous advection in that norm, and summable velocity amplitudes at interior times. The proof covers zero frequency, computes the 2π derivative and Laplacian, eliminates the pressure gradient by projection and integrates the mode ODE. Both domain proofs now use the same measured flux-row expansion.

Leaner-02 built +PriorityIdentities.FouriermanPeriodicFlux:leanArts and +PriorityIdentities.FouriermanEuclideanFlux:leanArts. Log /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-periodic-front-90216ed-build.log. Source SHA-256 values are 90216edb9b3056575f07107b3d00dc42eeeeb729f586eea08ae1dc116552cd20 (periodic), d34a9ef00aed24f551c24a9204bd07d31b181e75810a00a598c98e5e8e457ff3 (Euclidean), and 0ee30cf4b4762d91c423d6aae5986a4842d978ff4a02c138d1d2098081a48d96 (restart). The printed axiom reports contain propext, Classical.choice and Quot.sound. Remaining steps include realizing the periodic compact-front Fourier coefficients as the bounded weighted L¹ comparison path, Euclidean time integration, classical reconstruction through the endpoint and comparison with the same QFB trajectory.

## Same physical velocity on periodic compact-front intervals

Commit 9c41550 proves Bochner integrability of the elapsed convection for both frequency measures and uniqueness against a second mild path whose weighted norm extends continuously to zero at the slice. The first-crossing argument applies on the full common interval without a contraction-ball hypothesis on the comparison solution. On the periodic lattice the continuous mode evaluations assemble the classical Duhamel formulas into a single Fourier L¹ equation. Inversion of the absolutely convergent Fourier series identifies the original physical velocity at every point throughout the common interval.

Commit 5611893 supplies the needed summable coefficient envelope and finite slice budget from a physical derivative hierarchy. Starting from the original velocity, apply 1-Δ successively (d-1)+2 times on the compact front window, with continuous physical coordinate derivatives at each step and top iterate continuous in the spatial uniform norm in time. The theorem fourierman_periodic_restart_of_derivatives constructs the fixed point at the native budget horizon and proves the physical velocity bound ‖u(t)‖∞ ≤ 2 M t^(-1/4) for each positive elapsed time in the intersection with the front. Its hypotheses include the mean-zero physical slice and the classical unforced momentum and divergence identities on the window. The derivative witnesses remain explicit. It does not construct a smooth continuation across the endpoint or identify the QFB tail.

Native Leaner-02 built +PriorityIdentities.FouriermanPeriodicFlux:leanArts and +PriorityIdentities.FouriermanEuclideanFlux:leanArts with pinned dependencies. Logs /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-physical-overlap-2791e75-build.log and /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-physical-bound-1821c3d-build.log. Final periodic source SHA-256 1821c3dd6cfba15f7aac8e4bcc5577befc7867ba1407a7d9087f25a3657c1658, lattice 32cb2aa41fd0f528e9102de4d43733955114f9f604f089a57fc9d163f6c5486d, restart a0ee62fec1f8167d7c51cc6735c27544a5fd1a275d15a6bd1002476bfb7f3e00. All printed proof closures for the physical overlap and derivative theorems use propext, Classical.choice and Quot.sound. Euclidean physical time integration, smooth continuation and normalized-pressure identification with the same QFB trajectory are outstanding.

## Whole-space physical momentum in every finite dimension

Commit 05ce60c proves the heat-filtered Fourier momentum equation at each time slice and each positive heat lag, almost everywhere in frequency. The conservative physical equation and zero divergence hold almost everywhere in space. The velocity is C² with square-integrable velocity, first and second derivatives and integrable Plancherel amplitude. The supplied time derivative is square-integrable. Pressure is C² with square-integrable gradient and its first derivatives. Pressure itself can have an arbitrary additive constant. FouriermanEuclideanMomentum derives the velocity and Laplacian multipliers, removes the pressure by mixed-derivative symmetry, fixes the solenoidal velocity by Leray projection and identifies the nonlinearity with the existing measured restart convolution. The physical equation supplies square integrability of the conservative nonlinearity.

Native Leaner-02 built +PriorityIdentities.FouriermanPeriodicFlux:leanArts and +PriorityIdentities.FouriermanEuclideanMomentum:leanArts with pinned dependencies. The latter imports FouriermanEuclideanFlux. Log /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-euclidean-momentum-66a7f8e-build.log. Source SHA-256 values are 66a7f8e72909c1351028576122e86a6cb791bf733940f8febd24cf85dd185c30 (momentum) and 09bd26d5b11f024880dac7ad1a29a6d35d4ebf339f03dd5fa52436e932d7a8f0 (flux). Each of the five new printed theorems reports propext, Classical.choice and Quot.sound. Whole-space time integration from a strong L² physical velocity path, classical continuation past the endpoint and matching that continuation to the same normalized-pressure QFB trajectory remain open.

## Whole-space Duhamel and physical restart identification

Commit 80c52cc integrates the physical momentum equation along a strong L² velocity path on a compact window. The proof restricts to sets of finite frequency measure, differentiates the bounded integrating factor in Fourier L¹, and exhausts all frequencies. The time integral is the actual measured bilinear convection of the restart. Given d+1 physical applications of 1−Δ with the highest iterate continuous in L², the proof derives the continuous Fourier L¹ amplitude and the initial weighted square budget. For every time t>0 on the common interval ending at min(b,h), with h the budget-controlled restart length, inverse Fourier synthesis gives the original velocity at every spatial point, with norm bounded by 2 M t^(-1/4).

Native leaner-e-02 built +PriorityIdentities.FouriermanPeriodicFlux:leanArts and +PriorityIdentities.FouriermanEuclideanFront:leanArts. The pinned build recorded all four whole-space Duhamel, overlap and derivative endpoints with propext, Classical.choice and Quot.sound. Log /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-euclidean-front-9a6059a-build.log. Source SHA-256 values are 9a6059ae86ad5577021cf74205937f4b09dd3a7f24196b4a0c2b890b6cf4443f (front) and 3e037460959bd20b86326a7d2fbf34f4c1220bf02a53c6c07be7670287833f63 (flux). Remaining obligations include regularity and normalized pressure of the restarted velocity beyond the original front, and weak–strong agreement with the QFB path at the cutoff in each domain.

## Same-trajectory gluing and finite-budget endpoint crossing

Commit 53244a1 gives a smooth normalized classical splice in both domains under overlap with the same weak solution. Strict-restart uniqueness also selects one weak solution if every shorter classical prefix admits a global admissible weak extension. Native leaner-e-02 built FouriermanMatchedTail in the pinned H0108 project. The log is /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-matched-tail-191cd56-build.log, source SHA-256 191cd564b028b51cc55b86ccddd0c35883f3113350a5c0a5ba2909e81047f7e2.

Commit d4f1ef3 gives both domain-specific finite-budget endpoint crossings. For every a<T a native restart slice s>a can be chosen with lifetime greater than twice T-s. A single measured Fourier mild path matches the physical velocity at each time in (s,T) and exists on the far side of T. The periodic version uses mean-zero data and the whole-space version uses the physical finite-energy front and its compact-window resolvent conditions. Native leaner-e-02 built +PriorityIdentities.FouriermanEndpoint:leanArts (8745 jobs). All six endpoint audit declarations printed propext, Classical.choice, Quot.sound. Source SHA-256 6a70fbaa7567d1a927e4f1eeba94d5bd63e05b8d40936ac640f5af9904a2bcb4. Log /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-endpoint-6a70fba-build.log.

The mild extension still needs positive-time classical smoothing and reconstruction of the normalized pressure beyond T, or a physical continuation theorem with the proved velocity bound. For QFB the native path class still needs compact-prefix weak extensions or a weak–strong comparison, as well as unconditional finite cutoff and every-path QFB where the source results do not supply them. The full Mejor goal is open.

## Uniform physical trace and full-interval Fourier solenoidality

Commit 376d742 reconstructs the spatially bounded continuous velocity of the measured restart in all positive finite dimensions. The torus synthesis is normally convergent in the uniform norm and the whole-space synthesis uses the continuous inverse Fourier transform on L¹. The actual mild fixed point yields a sup-norm continuous physical extension through the old endpoint on each domain. An incoming uniform L² bound passes to the endpoint even on infinite volume. Integrable spatial linear tests have the same limits, so zero weak divergence pairings persist at the trace. In addition, the entire mild restart from Leray-fixed slice data is Leray-fixed at every positive elapsed time, including beyond the old endpoint. The proof uses the closed subspace of frequency L¹ with values orthogonal to the wavevector and shows that both the spatial and temporal Bochner integrals stay in it.

Native leaner-e-02 built +PriorityIdentities.FouriermanUniformTrace:leanArts and +PriorityIdentities.FouriermanSolenoidalRestart:leanArts against the pinned dependencies. The build finished all 8747 jobs. All six audited declarations used only propext, Classical.choice and Quot.sound. Source SHA-256 values are be4407fb2a5c39d054568fd758545dcb223177dbd1406626f4968e4f29f1f4f5 (uniform trace) and 2effe2ea2a1574c8a3d9c312975ccfe2adeff53664c9998fa37f21668f78964b (solenoidal restart). Log /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-uniform-solenoidal-be4407f-2effe2e-build.log.

The trace result does not yet produce the classical velocity and normalized pressure on the far side of the endpoint. Positive-time smoothing and the classical momentum equation remain, along with weak-path comparison or admissible compact-prefix weak extension and any missing native all-dimensional QFB input.

## Pressure on the restarted velocity

Commit 09aa816 reconstructs the scalar pressure from both copies of the actual unweighted Fourier velocity. For every positive elapsed time r, the scalar amplitude has L¹ norm at most (2 M r^(-1/4))². The pressure projection identity holds for every positive heat lag with the original unprojected convection. On the whole space inverse synthesis followed by subtraction of the value at the origin gives p(0)=0. On the unit torus Haar centering of the normally convergent scalar series gives mean zero. These are complex Fourier readouts on the same solenoidal mild orbit. To conclude classical continuation one still needs positive-time joint smoothness, real velocity and pressure for real data, and the differential physical momentum equation with the time derivative on the extended interval. The test-limit and weak-energy statements in the preceding entry concern the trace at the old endpoint. General weak comparison or admissible compact-prefix extension and missing native QFB hypotheses remain as previously recorded.

Native leaner-e-02 built +PriorityIdentities.FouriermanPressure:leanArts with pinned dependencies, 8748 jobs. Five pressure audit declarations including fourierman_restart_pressure_momentum printed only propext, Classical.choice and Quot.sound. The build rechecked scalar/vector lattice synthesis and the uniform trace and solenoidal modules. SHA-256 values are 78844433edf30fbb17764fe1ece49bc454fa725520340dea5f714263a291b358 (uniform trace) and 48ff5efee67203ff121e6dfbdb4d716294308636d231f3655794b7fba3a158fe (pressure). Log /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-pressure-48ff5ef-build.log.

## Real physical continuation along the mild orbit

Commit 55274d7 proves conjugate reflection equivariance of the projected heat convection and uses uniqueness on the actual native restart horizon to prove Hermitian symmetry of the entire unweighted velocity. The scalar pressure multiplier preserves the same symmetry. Torus Fourier coefficients of real velocities have this property. In the whole space the proof extends the Schwartz Fourier conjugation identity to the Plancherel transform by density in L², requiring no extra L¹ hypothesis on physical data. At each positive restart time both normalized pressure and the synthesized velocity are real, pointwise on the full torus or Euclidean space, including after the former endpoint. The gauges are zero Haar mean on the torus and zero pressure at the origin on the whole space.

Registered leaner-e-02 built +PriorityIdentities.FouriermanReality:leanArts at locked native dependency revisions (8749 jobs). Six checked endpoints, including both domain readouts, print only propext, Classical.choice and Quot.sound. Source SHA-256 bc2317a2216b9135b0a25b805befff7dc6b8f42f6fad16259bff26f98a1b1ea1. Build log /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-reality-bc2317a-build.log. Full classical continuation still needs positive-time smoothing and the differential physical momentum equation; the path comparison and missing QFB hypotheses are unchanged.

## Positive-time Fourier moments of the same mild velocity

Local commit 3041e8f proves the unweighted time-shifted mild equation and uniform Fourier moments of every order on compact positive-time intervals for a subadditive wave norm. The integrable heat-convection kernel gains one half derivative at each step. Physical differentiation and identification with the classical solution in both domains, and same-trajectory QFB inputs, remain to be verified.

Registered worker leaner-e-02 passed the pinned Lake target PriorityIdentities.FouriermanSmoothing (8747 jobs). Both theorem audits list only propext, Classical.choice and Quot.sound. Source SHA256 fdb30be14fcee74f466827ad363b5afc47ef33d3524f4f9035680618fb8b5d3e. Native log /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-smoothing-fdb30be-build.log.

## Spatial regularity of the actual restart

Local commit 9b65dbe. The velocity and the matching origin-normalized pressure on Euclidean space and the velocity and pressure series on the real cover of the unit torus are spatially C-infinity at every positive elapsed time. The torus proof applies to any constant normalizing the verified series, including its Haar gauge. The proof transports counting measure under the lattice embedding and differentiates the same Fourier integral. It also proves a weighted bilinear bound for the actual order-zero pressure amplitude.

Registered worker leaner-e-02, pinned Lake. Pressure passed (8748 jobs), and SpatialRegularity passed (8750 jobs); all five new audited declarations have only propext, Classical.choice and Quot.sound. Logs under /tmp/mejor-fourierman-lake-_4dwtxzt/: fourierman-pressure-weighted-59fee4f-build.log and fourierman-spatial-9c99db7-build.log. Source SHA256: 59fee4f2fd625ed4032aeb028b431d89d3572c602c429c8abd86e54212c85e24, 9c99db732bfe29001d72fe6912369e87e90782affe3255186b61cefec3af28c5. Time differentiation, pointwise physical momentum and unconditional same-weak-trajectory QFB gluing remain open.

## Time-continuous Fourier multipliers and the heat generator

Local commit 6134a8e. The same mild velocity gives a time-continuous Wiener amplitude under any polynomially bounded measurable linear Fourier symbol. The native heat semigroup has a strong right derivative at zero heat time on each positive-time slice. Its value, the multiplier -ν|wave|² applied to this velocity, is time-continuous on the whole positive restart interval. Native pinned Lake on leaner-e-02 passed all four theorem audits with the three foundational axioms; build completed (8748 jobs). Log /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-generator-724a7e8-build.log. Source SHA256 724a7e8cbfa7cb2692175cd8d297236cb72c9a0468792707636fc8fb149b66b3. The differentiated nonlinear term is still needed for the full momentum equation.

## Strong time evolution across the former cap

Local commit 605b9f1. The convection with zero heat lag has an integrable second wave moment on every compact positive-time interval. Its heat-regularized approximants converge uniformly in Wiener norm with error linear in the heat lag. The time-shifted mild equation now yields a continuous full time derivative in Wiener norm. The new physical endpoint theorems use the same restart that agrees throughout the pre-cap overlap. Its velocity is differentiable in the spatial sup norm across the former cap, with continuous derivative given by synthesis of the viscous, conservative convection and pressure-gradient amplitudes, and with spatially smooth velocity and normalized pressure at each positive slice.

Registered worker leaner-e-02, locked dependencies. Native Lake compiled StrongEvolution (8749 jobs) and PhysicalEvolution (8753 jobs). All seven printed declarations have only propext, Classical.choice and Quot.sound. Build logs under /tmp/mejor-fourierman-lake-_4dwtxzt/: fourierman-evolution-c1dad02-build.log and fourierman-physical-evolution-dc786a8-build.log. Source SHA256: c1dad025aa261c9617fd7e388f6e7eae32f5540c00cfc0c5bd8607d7a25b3fa3, dc786a8896c8bf45525d4fe7e23e632dbafb73849124d49efd9082d2df953427.

Remaining physical step: identify the synthesized Fourier momentum terms with the ordinary physical Laplacian, advection, divergence constraint and normalized pressure gradient, and deliver the required joint time-space smoothness, overlap pressure equality and native maximal-front admissibility. Independent QFB gap: on both domains the all-dimensional specification needs weak–strong agreement of the original path and the finite every-path cutoff, in particular additional critical-scale control in dimensions five and higher.

## Ordinary physical momentum of the solenoidal Fourier slice

Local commit 43fb434. On either measured spectrum, inversion takes the i-times-wave coordinate multiplier to the physical Fréchet partial, and the negative squared wave norm to the physical Laplacian. The divergence-free identity shifts the frequency in the conservative convection, which then inverts to ordinary pointwise advection. Normalizing the synthesized pressure by a spatial constant preserves its physical gradient. The resulting equality is the componentwise physical Navier–Stokes momentum equation with zero physical divergence. The pressure and velocity moments for the original orbit are exported from SpatialRegularity.

Pinned native Lake on leaner-e-02. SynthesisCalculus and MomentumIdentity pass (8754 and 8755 jobs), with the two calculus and three momentum declarations printing only propext, Classical.choice and Quot.sound. Final momentum log /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-momentum-identity-0124bf7-build.log; calculus log /tmp/mejor-fourierman-lake-_4dwtxzt/fourierman-calculus-2326870-build.log. Source SHA256: 23268701f421b3bf4a8c22dad33567e53043066eea0ac46d12d3abaedf41812b, 0124bf7adeb3751a48cc40a62fbfeeef2d57d0a734a21356786abdd6b5037ac1, daab0919f830e6299b313fc925d7d32f4b6f9ef8d7bad892e30a004c03666272.

## Finite-budget pointwise continuation on both domains

Local commit 31ff6ad. The matched Euclidean and periodic restarts satisfy the physical pointwise momentum equation and zero divergence beyond the old cap under the finite-budget front hypotheses. The five audited declarations include normalized pressure agreement on a common open velocity overlap. Native Lake on leaner-e-02 passed the pinned FouriermanPointwiseEndpoint target (8756 jobs). Source SHA256 3e424f0a2d1573269fa66324e1fd6b193585962fdcd00a4d709558426433be1b. All five declarations print only propext, Classical.choice and Quot.sound. Outstanding requirements include joint real spacetime smoothness, comparison to the native maximal front, and the same weak trajectory in all dimensions.
e1605254bb0665ae8979960c0aa80c14996855404515930fb6bb623da0f88e9b  /tmp/mejor-r14-domain-build.log
