# Modified NSE v2.25 for Lean 4.33.0

## Physical viscosity union in any finite dimension

For the unforced periodic equation, write Regᵈ(ν,a) for existence of a global classical velocity and pressure with initial datum a. The target is

    ⋃_{ν>0} {a | Regᵈ(ν,a)} = C∞_{σ,0}(𝕋ᵈ).

The order of the quantifiers is ∀a ∃ν>0. Each smooth, mean-zero, divergence-free datum can have its own viscosity. Your Windows compiler checked v2.19. Your v2.20 run stopped at two Fourier synthesis proof steps and the continuity modulus for the Galerkin limit. Version 2.21 repairs those three steps. Version 2.21 reached PhysicalLimitMean and FourierWindowEvolution. Version 2.22 revises the nonzero character integral and the finite Galerkin transport identity on a closed time window. Version 2.22 reached FourierTimeJets and SpacetimeDirectional. Version 2.23 revises the order-zero Fourier estimate and the directional derivative of the synthesis on the closed forward half-space. Version 2.24 revises the v2.23 proofs of pressure symmetry, physical momentum balance, convolution summability and the derivative at the initial time. The v2.24 run reported one failure in PhysicalTimeDerivative. Version 2.25 identifies the bound used to differentiate the Fourier sum with the explicit coefficient majorant. Compiler verification of the all-dimensional theorem is pending.

The new declaration `ModifiedNSE.monster_theorem_regular_all_dimensions (d : ℕ)` has only the dimension as an argument. Its conclusion uses the same physical velocity-and-pressure definition `Periodic.Regular` as v2.19. `regular_above_fourier_threshold` gives the stronger sufficient condition

    ν > (d+1) M_d(a),     M_d(a) = Σᵢ Σₖ (1+|k|₁)ᵈ |âᵢ(k)|.

The proposed proof constructs a Galerkin limit at ν₀(a)=1+(d+1)M_d(a). At this one viscosity, rescaled Wiener weights control every polynomial Fourier moment. Uniform convergence on finite time windows gives the full, untruncated Fourier evolution. Termwise differentiation reconstructs a jointly smooth real velocity and a mean-zero pressure satisfying the unforced equation through t=0. Physical amplitude–time rescaling gives every ν strictly above the displayed threshold. The converse inclusion follows by evaluating a global classical solution at time zero. The threshold is sufficient. The proof makes no assertion of optimality.

### Using the NSE-A and NSE-B link

The cached native result is at fixed positive viscosity in dimension three. It proves that equivalence of the two universal physical assertions is equivalent to two-way transfer of whole-space and periodic obstructions. With the expanding-box criterion it gives a reduction to cofinal dyadic boxes. The proof of `NativeBoxes.whole_boxes_iff_periodic_fourier_coverage` invokes the native tower reduction directly. The comparison hypotheses occur in its signature. The direct native adapter `NativeBoxes.nseA_iff_outside_fourierClass` invokes `equivalence_iff_obstruction_transfer` and discharges all periodic data in the native Fourier class.

The combined public declaration is `ModifiedNSE.monster_theorem_nseab d`. In arbitrary dimension, `nseab_equivalence_iff_large_fourier_obstruction` expresses A↔B as transfer between a whole-space failure and a periodic failure with (d+1)M_d(b)≥ν. With a fixed-viscosity A/B link, `nseA_iff_remaining_physical_data` reduces A to testing just the periodic data satisfying that lower bound. The new physical construction supplies regularity on the entire strict complementary ball. The theorem identifying a transfer with the equivalence and the proofs supplying actual cross-domain transfers are separate declarations with their own hypotheses.

For an arbitrary finite dimension the unit-viscosity rescaling is exact for the physical equation. If v solves at viscosity one with datum a/ν, then u(t,x)=νv(νt,x) solves at viscosity ν with datum a, and pressure scales by ν². The same change of variables in reverse gives `Periodic.regular_iff_unit_scale`.

Define Mₘ(a)=ΣᵢΣₖ(1+|k|₁)ᵐ|âᵢ(k)|. The B test at unit viscosity uses the periodic ball Mₘ(b)<ε. The A test uses solenoidal Schwartz data on ℝᵈ with initial squared Fourier moment of degree d−2 below δ², where the Lean index uses natural subtraction.

* `SmallDataAB.A_to_B_iff` proves that regularity transfer A→B on these balls is equivalent to transferring a periodic counterexample to a whole-space counterexample in the same dimension.
* `SmallDataAB.transfer_of_peakComparison` gives a sufficient analytic input for that direction. Every small periodic datum has a matched small whole-space datum at the same viscosity, with finite affine upper bounds for the periodic normalized peaks in terms of the whole-space peaks on each integer horizon. Both families carry their physical comparison estimates.
* `monster_theorem_regular_via_nseab` takes regularity on the whole-space ball and the B-to-A counterexample transfer. It gives the displayed physical equality. Its pointwise form `regular_via_nseab` proves Regᵈ(ν,a) whenever ν>Mₘ(a)/ε and ν>0. The native three-dimensional universal reduction supplies neither of these arbitrary-dimensional inputs by itself.

The box-normalization identity `Boxes.sampled_inverse_radius_sum` applies to every finite set of sampled frequencies. For the rescaled velocity on a box of side L, division by the unit-mode angular radius leaves L⁻ᵈ times the inverse physical angular radius on the sampled whole-space spectrum. This identity concerns the initial spectrum. The cross-domain comparison above concerns the evolving solution.

### Mathematical proof on the period-one torus

For d≥2 choose an integer m>d/2+1. On the torus of period 2π, Pizzocchero's Lemma 4.1 gives a global smooth solution for any viscosity μ>Gₘ‖b‖Ḣᵐ, with smooth divergence-free mean-zero datum b. Given period-one a, take b(y)=a(y/(2π)). A solution w on the larger torus gives a period-one solution u(t,x)=w(2πt,2πx) with viscosity ν=μ/(2π). In the paper's orthonormal Fourier convention, ‖b‖Ḣᵐ ≤ (2π)^(d/2) Mₘ(a), by ℓ²≤ℓ¹. Thus every ν>Gₘ(2π)^(d/2−1)Mₘ(a) suffices. A smooth pressure is recovered by solving the mean-zero periodic Poisson equation for the divergence of the convection term. Conversely, the time-zero trace of a global smooth solution in the project contract is admissible. For d=1 incompressibility and zero mean force a=0. The d=0 velocity space contains only zero.

Livio Pizzocchero, “On the global stability of smooth solutions of the Navier–Stokes equations,” Applied Mathematics Letters 115 (2021), 106970, Lemma 4.1. [Author’s manuscript](https://air.unimi.it/retrieve/dfa8b9a5-53a5-748b-e053-3a05fe0a3a96/global_definitivo.pdf).

`monster_theorem_regular_of_homogeneousSobolev` isolates this physical small-ball input in Lean and derives the union from it. The paper's statement is an external mathematical result.

## The viscosity-union theorem

For smooth, divergence-free, mean-zero data on the unit torus in dimension d, let Q(ν,a) be any finite nonnegative observation time. The joint class requires global classical regularity, a maximal physical solution surviving strictly past Q(ν,a), and a finite Fourier peak on [0,Q(ν,a)] for the Galerkin tower attached to that solution. All three properties use the same viscosity.

| Lean declaration | Statement and required inputs |
| --- | --- |
| `ModifiedNSE.monster_theorem_fourier` | The union of the one-window Fourier classes over positive viscosities equals all smooth admissible periodic data in every finite dimension. The Galerkin tower and bound are constructed from the datum. |
| `ModifiedNSE.monster_theorem` | The union of the joint classes equals the same periodic data space. Each datum supplies the package’s maximal classical solution, estimates and comparison with its tower at its single witness viscosity. |
| `ModifiedNSE.monster_theorem_regular` | The union of the global classical regularity sets themselves equals the full periodic data space, with the same hypotheses. Admissibility in the forward inclusion follows by restricting the global solution to time zero. |
| `ModifiedNSE.monster_theorem_iff` | At a fixed viscosity and the certified restart cutoff Q=B/r, global regularity is equivalent to strict survival, which is equivalent to finiteness of the peak through Q. This uses the v2.17 budget and comparison hypotheses. |
| `ModifiedNSE.monster_theorem_three`, `ModifiedNSE.monster_theorem_three_regular` | In the native periodic three-dimensional formulation both unions hold with no additional analytic input. The joint class uses the actual QFB cutoff and the canonical Galerkin coefficients. |
| `ModifiedNSE.Euclidean.monster_theorem` | On Euclidean space the union is all divergence-free Schwartz data. It requires the whole-space physical inputs and a small-data propagation estimate for the physical Fourier charge at the selected viscosity. |

On the torus one witness works for every finite observation window:

    M_d(a) = ∑ᵢ ∑ₖ (1 + |k|₁)^d |âᵢ(k)|
    ν_d(a) = 1 + (d + 1) M_d(a).

The estimate is uniform over every cutoff and all forward times. With the supplied physical inputs this controls the same tower on every interval and gives infinite lifetime. This argument proves the viscosity union for an arbitrary observation time even when no restart budget has been supplied for that time. At a viscosity prescribed in advance, the one-window equivalence applies at a certified cutoff.

In the Euclidean declaration, m_j(a) denotes the squared angular Fourier moment of degree j. The witness is ν=(1+√m_(d−2)(a))/ε, with ε>0 and natural subtraction of indices. The extra estimate bounds the actual degree-(d−1) Fourier moment along the preterminal solution by K times its initial value under initial critical smallness. The native three-dimensional and arbitrary-dimensional periodic formulations use their respective data types.

The v2.17 modules passed on the Windows Lean 4.33.0 compiler. The v2.18 build stopped at the time-zero membership proof in monster_theorem_three_regular. Version 2.19 unfolds forwardSpacetime there and proves the resulting real inequality. The supplied Windows compiler log confirms v2.19 built both public targets.

## One observation horizon on Euclidean space and the torus

For the unforced problem on ℝᵈ and the mean-zero unit torus 𝕋ᵈ, let τ be the maximal classical lifetime. Suppose the integral of a cost along the solution is at most B on every preterminal interval, and a cost strictly below r > 0 at an eligible time permits a global restart. Eligible times must have full measure on each such interval. If τ > B/r, there is an eligible time of cost below r before τ. Thus τ is infinite exactly when τ > B/r. Under the existing Fourier comparison estimates, this is equivalent to finiteness of the Fourier peak on the single closed window [0,B/r].

Write E = ‖a‖₂² and let εν be a sufficient threshold for restarting the solution in the homogeneous Sobolev norm of order d/2−1. The constant ε refers to the chosen domain and normalization.

| Dimension | Observation time from the kinetic energy inequality and a small-data restart |
| --- | --- |
| 3 | E² / (2 ε⁴ ν⁵). On the native unit three-torus the previously checked cutoff is E² / (8π² ν⁵). |
| 4 | E / (2 ε² ν³). |
| d ≥ 5 | If M bounds the physical squared Sobolev norm of order (d−1)/2 on each preterminal window, the cutoff is E M^(d−4) / (2ν (εν)^(2(d−3))). |

A measured finite window can also be used in high dimension. If H is strictly before τ, take M to be the supremum of that squared norm on [0,H]. The strict inequality E M^(d−4) < 2ν H (εν)^(2(d−3)) then guarantees a small restart slice. The inequality is a sufficient test; using just the kinetic energy estimate leaves M uncontrolled when d ≥ 5.

The new declarations in `ModifiedNSE.SingleWindow` include `periodic_regular_iff_peak`, `euclidean_regular_iff_peak`, `restartBudget_of_dissipation` and `subcritical_time_of_multiplier`. These statements accept the relevant physical estimates as inputs. Your v2.16 build checked the earlier Fourier comparison and viscosity-union modules. Your Windows compiler checked both public targets in v2.17.

## Viscosity union in every finite dimension

The target is the following equality on the periodic unit torus, with the viscosity allowed to depend on the datum.

    ⋃_{ν>0} F(d,ν) = C∞_{σ,0}(Tᵈ; ℝᵈ).

Here the right side consists of smooth periodic real vector fields with zero mean and zero divergence. In F(d,ν) the datum belongs to that class and admits an actual Fourier–Galerkin tower whose Fourier multiplier has a finite peak on each bounded time interval along arbitrarily large cutoffs. In dimension d the squared multiplier is (2π|k|)^(d−1) for k ≠ 0. This definition uses the observation horizons from the arbitrary-dimensional package. For positive viscosity it agrees with the previous normalized per-tower predicate `Periodic.FourierFinite`.

Let |k|₁ be the sum of the absolute integer coordinates. An explicit sufficient bound comes from the initial physical Fourier coefficients:

    w(k) = (1 + |k|₁)^d
    M    = ∑_{k ∈ ℤᵈ} w(k) ∑ᵢ |âᵢ(k)|
    ν    ≥ (d + 1) M,   ν > 0.

For such a viscosity every Galerkin tower from a, all cutoffs N, and all times t ≥ 0 satisfy

    ∑_{0 < |k| ≤ N} (2π|k|)^(d−1) ∑ᵢ |û_{N,i}(k,t)|² ≤ (2π)^(d−1) M².

The bound is sufficient and may overestimate the viscosity needed by a particular field. The choice ν = 1 + (d+1) M gives a positive witness for every smooth datum. A single viscosity that works for all smooth data would be a stronger assertion.

### Derivation

1. Integration by parts in the periodic coordinates controls each initial Fourier coefficient at every polynomial order. The degree 2d+1 estimate and summability of a lattice power of order d+1 make M finite.
2. At each cutoff the projected ODE preserves reality and zero Fourier divergence. The nonlinear energy term cancels, so the finite-dimensional dissipative ODE gives a forward trajectory for every nonnegative viscosity. The construction supplies the tower used in the set equality.
3. Let X be the weighted sum of component magnitudes of the cutoff state. Let Y be the same sum with an extra factor (2π|k|)². Submultiplicativity of w, the nonzero lattice gap and the component bound on the Leray projection give a bound (d+1) X Y for the weighted nonlinear term, independent of N.
4. At each active mode the scalar damped equation forced by the magnitude of the actual nonlinear term gives a differentiable upper bound on the complex magnitude. Their weighted sum U starts at X(0) ≤ M. Its derivative is at most ((d+1)U−ν)D, where D ≥ 0 is the corresponding weighted sum with one extra Laplacian factor. An integrating factor gives U(t) ≤ M under the displayed threshold, including equality.
5. The quadratic Fourier sum is at most (2π)^(d−1) X². Thus one bound works at every cutoff for all time. Taking the viscosity union gives the equality. The result concerns Fourier membership. The separate all-dimensional physical PDE equivalence retains its stated hypotheses.

The main declarations under `ModifiedNSE.ViscosityUnion` are `iUnion_fourierClass_eq_smoothData`, `mem_fourierClass_of_large`, `all_cutoffs_bound`, and `mem_fourierClass_iff_normalized`. The independent typed entry point is `ModifiedNSEViscosityUnionChecks`.

On an authorized Netcup worker with Python 3.11 or later, the included preparation command stages the dimension target in an existing configured overlay. Substitute the actual overlay path.

    python3 PrepareNetcup.py --project /path/to/modified-nse-4330-v2

The cached Lean 4.33.0 build target for the authorized worker is `+ModifiedNSEViscosityUnionChecks`. This target can be checked using the v2.10 dependencies independently of the v2.11 native three-dimensional additions. Source preparation and compiler verification are separate steps.


## Fixed-viscosity coverage and direct admission

Fix a positive viscosity ν on the unit three-torus. Write X for the smooth, mean-zero, divergence-free physical data, and Fν for the native Galerkin coefficient class defined in v2.10. Its bound holds on the datum-dependent closed QFB window, uniformly in time along arbitrarily large cutoffs.

**A direct route from Fν to regularity.** The new declaration `NativeCoverage.regular3_of_mem_fourierClass` constructs a global physical solution from membership in Fν. The Galerkin bound itself is the analytic input. The proof extracts increasing cutoffs from the membership witness. The cubic enstrophy inequality extends their common bound from the QFB endpoint H to H + δ, where δ is positive and independent of the selected cutoff. Integration gives a common time-integrated H² bound on this longer window. Higher-order estimates and compactness along the same sequence produce a local smooth flow with the prescribed initial coefficients. The native finite-cap theorem gives a global classical pair. Consequently, proving Fν = X would imply periodic NSE-B at ν with no separate smooth-window comparison assumption. For the converse implication from physical regularity to membership, the Lean equivalence in v2.10 still takes the comparison hypothesis.

**Data covered at every amplitude.** Write b(p) for the initial vector Fourier coefficients. The parallel-flow condition is imposed on the coefficients of the initial datum:

    (q · b(p)) b(q) = 0   for every pair of lattice modes p, q.

The dot product here is the bilinear contraction with the real frequency q. It contains no complex conjugation. Each summand of the advective interaction then vanishes, including after a cutoff and scalar heat multiplication. Uniqueness of the finite equations identifies each canonical coefficient at a retained mode k at time t ≥ 0 with exp(−ν(2π‖k‖)²t) b(k). The enstrophy is bounded by its initial physical value at every cutoff and time. The declarations are `ParallelCoverage.canonical_heat_eq`, `ParallelCoverage.mem_fourierClass`, and `ParallelCoverage.regular3_of_parallel`. One-coordinate velocities e f with a smooth periodic profile depending on either or both coordinates perpendicular to e satisfy this condition. Their amplitude may be any real number.

For the native datum a(x) = A cos(2πx₁)e₀ (zero-based coordinates), the two coefficients at ±e₁ are A/2 in component zero. The squared homogeneous half norm is π A². The theorem `ShearExamples.exists_covered_with_halfEnergy` realizes every prescribed finite nonnegative value of this norm squared, at one fixed positive viscosity. At each positive viscosity, `ShearExamples.exists_covered_beyond_both_tests` gives a single covered shear whose squared critical norm reaches or exceeds the small-data threshold and whose QFB horizon strictly exceeds the previous local-time estimate.

The package still leaves the high-frequency bound open for general smooth interacting data outside the known inclusion tests. It also proves, by contraposition, that a singular datum would have to exceed every proposed high-mode bound at every sufficiently large cutoff somewhere on its QFB window. The time of the excursion may vary with the cutoff.

## Coverage of smooth periodic data in dimension three

Write X for the native class of smooth, divergence-free, mean-zero periodic fields. For ν > 0, Fν is the subset whose canonical Galerkin Fourier coefficients obey the v2.9 multiplier bound on their own QFB windows. With κ(k) = 2π|k|, define the squared homogeneous half norm of the initial datum by

    S(a) = ∑_{k ≠ 0} κ(k) |â(k)|².

The sum uses the vector squared modulus and is finite for each a in X. The project uses unit-period spatial coordinates. The following are the main statements in this build candidate.

| Declaration under ModifiedNSE.NativeCoverage | Statement |
| --- | --- |
| covered_of_lattice_sum_lt | If ∑ ‖k‖ ‖â(k)‖² < ν², the datum belongs to Fν and generates a global smooth solution. |
| canonical_uniform_of_criticalHalfEnergy_lt | If S(a) < 2πν², there exists B(a,ν) such that the enstrophy of every canonical cutoff at every forward time is at most B(a,ν). |
| covered_of_halfEnergy_bound | For a in X with S(a) ≤ S, every positive ν > √(S/(2π)) gives both membership in Fν and a native global smooth solution. |
| iUnion_fourierClass_eq_smoothData | The union of Fν over all positive viscosities is exactly X. The union and the two preceding estimates require no smooth-window approximation hypothesis. |
| fourierClass_eq_smoothData_iff | With the smooth-window comparison on one maximal front for each datum, Fν = X is equivalent to native NSE-B at this fixed ν. |
| fourierClass_eq_iff_remaining_high | For any fixed L ≥ 0, only modes with κ(k)² > L must be controlled, for the complementary data defined below. This set-theoretic reduction does not require the approximation input. |

For S(a) < 2πν², the native proof applies the imported caloric estimate to the projected equations and identifies their coefficients by finite-dimensional uniqueness. The corresponding global classical solution follows from the native small-data admission and gluing results. The threshold is sufficient; equality at the threshold is included in the residual test.

For fixed ν, two estimates give membership directly. The first is S(a) < 2πν². The second is T_Q(a,ν) ≤ T_local(ν,D(a)), where D(a) is initial enstrophy and T_local is the existing common Galerkin time. For each remaining datum, choose any fixed low-frequency threshold L ≥ 0. Kinetic energy dissipation and Bessel's inequality give

    ∑_{retained k, κ(k)² ≤ L} κ(k)² |û_N(k,t)|² ≤ L ‖a‖₂²

at every cutoff and forward time. To obtain Fν = X it therefore suffices, and is necessary, to bound the complementary sum uniformly over the QFB window along arbitrarily large cutoffs for each remaining datum. This uniform high-frequency bound is open in dimension three.

In dimension two, ModifiedNSE.TwoDimensional.boundedOn_class_eq_univ supplies full multiplier coverage on every finite window under the package's per-datum analytic inputs. Its underlying integrated estimate holds directly for each supplied Galerkin tower.

## All-dimensional multiplier criterion

On the periodic side the target is `ModifiedNSE.CoefficientCriterion.regular_iff_bounded_coefficients`. For dimension d ≥ 2 and an admissible datum a, take the Galerkin solutions issued from a. For each nonzero lattice mode k and time t, multiply its vector coefficient by (2π|k|)^((d−1)/2) and call the result b_N(k,t). Global regularity is equivalent, under the supplied front, estimates and approximation, to the following condition.

    For every positive integer horizon H there is a finite real B such that
    for arbitrarily large N, for every 0 ≤ t ≤ H,
        ∑_{0 < |k| ≤ N} |b_N(k,t)|² ≤ B.

The squared modulus sums all vector components. One bound covers all times on the window and all selected cutoffs. In three dimensions the multiplier on the amplitude is 2π|k|. The native theorem `ModifiedNSE.CoefficientCriterion.regular3_iff_bounded_coefficients` uses just the datum-dependent QFB window given its maximal front and smooth-window approximation. Obtaining the bound for every admissible datum remains open.

## Time-integrated Fourier criterion

Fix positive viscosity ν, dimension d ≥ 2, and a finite horizon H > 0. Let Q_N(t) be the squared homogeneous Sobolev norm of order (d−1)/2 of the solution at cutoff N. On the torus this is a sum with weight (2π|k|)^(d−1). On Euclidean space it is an integral with weight |ξ|^(d−1) in angular frequency, against dξ/(2π)^d. Define the action on the closed observation window by

    J(H) = liminf_N ∫₀ᴴ Q_N(t)² dt.

Given the same maximal solution, approximate evolutions, and preterminal comparison, Sobolev and Serrin estimates as in v2.5, J(H) is finite exactly when H < T*. Global regularity is equivalent to finiteness at each positive integer horizon. At H = T* < ∞ the action is infinite. The reverse implication uses Fatou’s lemma on the preterminal interval and divergence of the Serrin integral there. Time measurability of the cutoff square is derived from the periodic ODE, or from the almost-everywhere Euclidean Fourier ODE together with frequency support and Fatou. The result leaves the existence of the witnesses and the analytic comparison and continuation estimates as theorem arguments.

## The quadratic space–time coefficient condition

In the earlier three-dimensional formulation, take the temporal Fourier coefficients c_N(k,m) of each Galerkin mode on a window [0,H], normalized by 1/H. Write κ = 2π|k| and η = 2πm/H. The multiplier on the amplitude is M(k,m) = κ(1+η²)^(1/8). In the damped coordinates g_N(k,m) = κ exp(−rκ)c_N(k,m), the same quadratic sum is

    ∑_{k ≠ 0, m ∈ ℤ} |M(k,m)c_N(k,m)|²
        = ∑_{k ≠ 0, m ∈ ℤ} exp(2rκ)(1+η²)^(1/4)|g_N(k,m)|².

In dimension d ≥ 2 the corresponding multiplier is κ^((d−1)/2)(1+η²)^(1/8). On each fixed finite window, the time Sobolev embedding from H^(1/4) into L⁴ bounds the integrated action by a window-dependent constant times the square of this quadratic sum. Thus a finite bound along arbitrarily large cutoffs, for every positive integer H, suffices under the integrated criterion's hypotheses. This space–time implication is a mathematical consequence. The new Lean declarations cover the spatial coefficient equivalence above.

## Periodic action in dimension two

For a two-dimensional cutoff velocity set E = ‖u_N‖₂² and D = ‖∇u_N‖₂². Fourier Cauchy–Schwarz gives Q_N² ≤ E D. Solenoidality and reality cancel the projected transport power in the Fourier ODE, so E′ = −2νD. Integrating the derivative of E² and applying Bessel’s inequality to the initial coefficients gives

    ∫₀ᴴ Q_N(t)² dt ≤ [E(0)² − E(H)²]/(4ν) ≤ ‖a‖₂⁴/(4ν).

This holds for every supplied two-dimensional periodic Galerkin tower issued from a smooth admissible datum, at every cutoff and every nonnegative horizon. The right side is independent of the cutoff and horizon. It proves the Fourier action bound without a smallness, compact-window approximation or Serrin assumption. The implication from this bound to a global physical solution still uses the supplied maximal solution and comparison estimates.

For a periodic cosine shear of angular frequency λ and with squared initial L² norm E₀, a cutoff retaining both modes has Q_N(t) = E₀ λ^(d−1) exp(−2νλ²t). Direct scalar integration gives E₀² λ^(2d−4)(1−exp(−4νλ²H))/(4ν). This shows the constant in dimension two is sharp as H tends to infinity. At fixed H > 0 and d ≥ 3 the action can be arbitrarily large over smooth shears of fixed L² norm. Every individual shear in this family still has finite action. The Lean shell calculation supplies the underlying spatial ratio Q_N(0)²/(E(0)D(0)) = λ^(2d−4).

| Declaration under ModifiedNSE | Conclusion |
|---|---|
| `Periodic.budgetLimit_lt_top_iff_before`, `Euclidean.budgetLimit_lt_top_iff_before` | A single integrated Fourier budget detects crossing the maximal lifetime. |
| `AllDimensions.modified_nse_dimension_action` | Each domain’s universal regularity assertion is equivalent to its own integrated Fourier test under the indicated inputs. |
| `AllDimensions.nseA_iff_remaining_torus_action` | With a same-dimension A/B transfer and a certified regular class, the integrated test is needed only on its complement. |
| `TwoDimensional.cutoff_budget_le_energy_drop` | The quartic Fourier action on a periodic two-dimensional cutoff is bounded by the drop in squared kinetic energy divided by 4ν. |
| `AllDimensions.torus_two_action_bound`, `AllDimensions.torus_two_finiteAction` | The L² norm of the initial datum bounds the two-dimensional periodic action. |
| `ShellObstruction.cosine_shell_ratio` | Two active modes at fixed kinetic energy display the factor λ^(2d−4). |

The supplied Windows Lean 4.33.0 log confirms that v2.10 built ModifiedNSE and ModifiedNSEChecks. The v2.12 Windows run stopped in WienerConvolution, GalerkinExistence, and DimensionInitial. Version 2.13 corrects those proof steps and the same additive estimate in DimensionCoverage. The viscosity-union theorem and its hypotheses are unchanged. The supplied v2.13 log reports errors in the zero-mode Leray proof and the cosine shear example. Version 2.14 rewrites the zero-mode Leray map as the constant zero function and evaluates the shear conditional before simplifying its coefficient identity. The cached build includes the arbitrary-dimensional viscosity-union check and the separate shear example. The v2.14 compiler reached the zero-frequency continuity goal in DimensionCoverage. Version 2.15 supplies the continuity proof for the constant zero function. The supplied v2.15 build reached LatticeMoments. Version 2.16 updates the lattice-moment proof in that module. The supplied Windows log confirms that v2.16 built both public targets. The supplied Windows log confirms that v2.17 built the single-window module and both public targets.

## Fourier criterion in dimension d

For positive viscosity ν, a finite horizon H > 0, and d ≥ 2, use s = (d−1)/2. For each spectral cutoff N, let Q_N(t) denote the squared homogeneous Sobolev norm of order s of the approximate solution at time t. On the unit torus this is the sum of (2π|k|)^(d−1) times the squared modulus of its ordinary vector Fourier coefficient over the nonzero modes. On Euclidean space it is the integral of |ξ|^(d−1) times the squared modulus of the angular Fourier transform against dξ/(2π)^d. Torus cutoffs are finite Galerkin ODEs. Euclidean cutoffs keep a ball of continuously varying frequencies.

Let P(H) be √H/ν^(3/2) times the limit inferior over N of the supremum of Q_N(t) for 0 ≤ t ≤ H. The single-window result is P(H) < ∞ if and only if H < T*, where T* is the maximal classical lifetime. Global regularity is equivalent to P(n) < ∞ for every positive integer n. The finite bound may depend on the datum, dimension, viscosity, and horizon.

The theorem takes an actual maximal classical solution, an approximate solution family satisfying the projected equations with the same datum, and analytic estimates as inputs. On compact intervals strictly below T*, it needs an upper comparison uniform in time and a pointwise lower comparison as the cutoff increases. The finite-time barrier follows from the spatial Sobolev estimate into L^(2d) and the Serrin continuation estimate with exponents (4, 2d). On the torus, compact-window control of the actual charge is an input; on Euclidean space all polynomial Fourier moments on such windows are part of the strong solution class. The package does not establish those inputs for every dimension and datum. The single QFB horizon and small class in the earlier three-dimensional theorem are specific to its native contract.

For d ≥ 2 the explicit cosine shear with wave vector w perpendicular to its coordinate polarization and amplitude A satisfies the projected ODE. Its squared charge at every cutoff and nonnegative time is bounded by (2π|w|)^(d−1) A²/2. In d = 1 the projected solenoidal mean-zero tower has identically zero Fourier coefficients at nonnegative times.

| Declaration under ModifiedNSE | Conclusion |
|---|---|
| `Periodic.peak_lt_top_iff_before`, `Euclidean.normalizedPeak_lt_top_iff_before` | Detect the exact maximal lifetime on a single positive horizon, including blow-up at the endpoint. |
| `AllDimensions.periodic_datum`, `AllDimensions.wholeSpace_datum` | Equate global regularity and integer-window Fourier finiteness for one supplied datum and its solution witnesses. |
| `AllDimensions.modified_nse_dimension` | Equates each domain’s universal regularity assertion to its own universal Fourier test. |
| `AllDimensions.nseA_iff_remaining_torus_test` | Given a same-dimension A/B transfer and regularity on a class K, reduces NSE-A to the periodic test on the complement of K. |
| `ShearGeneral.cosineTower_charge_le`, `DimensionOne.finiteCharge` | Give the shear estimate and the one-dimensional zero-charge result. |
| `physicalCoeff_three_onTorus` | Identifies the new torus coefficients at d = 3 with the existing native coefficients. |

## Run with the existing Windows cache

Save Modified-NSE-4330-v2.25.zip in Downloads. At a Windows Command Prompt in Downloads, run

```cmd
cd /d "%USERPROFILE%\Downloads" && tar.exe -xf "Modified-NSE-4330-v2.25.zip" && call "Modified-NSE-4330-v2.25\Run.cmd" -Root "C:\G4330" -Processors 16
```

For a cached rerun use the command below.

```cmd
call "Modified-NSE-4330-v2.25\Run.cmd" -Root "C:\G4330"
```

The launcher prints `Modified NSE v2.25` and builds the three imported prerequisite modules before the public targets. It checks that Lake wrote each required object. It registers every bundled Lean module with Lake, including the `CInfSmall` and `Emperor` modules and the standalone `AnalyticalEmporerIdentity` import. It disables the package linters and quiets cached messages. Compiler errors still appear at the prompt, and warning or error details from Lake go to the build log. It uses the existing v2 build directory.

The launcher requires native Windows Lean 4.33.0, Git, and the completed NSEAB v5 project with its dependency checkouts and Lake build outputs. It locates the installed toolchain via elan or its native bin directory on PATH. If you keep your completed base elsewhere, pass its project directory explicitly.

```cmd
call "Modified-NSE-4330-v2.25\Run.cmd" -Root "C:\G4330" -BaseProject "D:\Lean\my-completed-NSEAB-project"
```

The base directory contains `lake-manifest.json` and `.lake\build\lib\lean\NSEABReduction.olean`. The v2.25 build uses that project and its existing mathlib checkout as local dependencies. The first run builds the bundled additions, including the CInfSmall and Emperor sources. Subsequent runs reuse Lake’s build outputs under `C:\G4330\modified-nse-4330-v2`. Diagnostics go to `last-build.log` in that directory. A successful command means both `ModifiedNSE` and the typed examples in `ModifiedNSEChecks` compiled locally.

## Three-dimensional prerequisites and target

Fix positive viscosity. Supply the native transfer between whole-space and periodic obstructions, the small-data analytic endpoints, and a proof that lifting a quotient-torus solution and its pressure gives a solution of the native physical equation. With those three inputs, NSE-A is equivalent to passing the periodic Fourier peak test on every native smooth datum outside the archived small class `Knu`. The test bounds the Fourier enstrophy of an actual maximal solution up to the datum’s QFB cutoff.

| Declaration | Scope |
|---|---|
| `ModifiedNSE.NativeAssembly.onTorus_fourierCoeff` | Identifies the Haar coefficient on the quotient torus with the native fundamental-cube coefficient, mode by mode. |
| `ModifiedNSE.NativeAssembly.criticalNorm_eq_native` | Identifies the two critical half-order norms on each native smooth, mean-zero, solenoidal datum. `criticalTerms_summable` gives convergence of the series. |
| `ModifiedNSE.NativeAssembly.nseB_iff_torusCoverage` | Equates NSE-B with the actual-solution Fourier test on all native smooth data for positive viscosity. |
| `ModifiedNSE.nseA_iff_remaining_torus_test` | Composes the native obstruction transfer, `CInfSmall.AnalyticEndpoints`, and `ModifiedNSE.NativeAssembly.EvolutionLift`. All three are theorem arguments. |
| `ModifiedNSE.regular3_iff_normalizedPeak_of_cutoff_le` | Equates regularity with finiteness of the normalized canonical Galerkin peak on one positive window reaching the QFB cutoff. Requires convergence of enstrophy on smooth preterminal windows. |
| `ModifiedNSE.sampled_iff_normalizedPeriodic_iff_transfer` | For the sampled whole-space test, takes expanding-box, sampling and smooth-window estimates as inputs and identifies the remaining A/B transfer. |
| `ModifiedNSE.regular3_of_initial_norm_test` | Gives native periodic global regularity when the explicit local existence time exceeds the QFB cutoff. The inequality uses just initial energy, enstrophy and viscosity. |
| `ModifiedNSE.Shear.cosineTower_finiteCharge` | Gives finite Fourier charge for an explicit three-dimensional Galerkin cosine shear of arbitrary amplitude. |

**Scope of the small class.** In these sources `SingularClosure.SmoothSigmaZero` uses `ContDiff ℝ ∞`. The older `CInfSmall.SmoothDatum` uses `ContDiff ℝ ⊤` on its lifted field. With this mathlib version, the second index is analyticity. Consequently the complement of `Knu` includes native smooth nonanalytic data, even at small amplitude. The Fourier coefficient and norm identifications retain the full native smooth domain. The separate `EvolutionLift` argument concerns transport of the PDE solution and its pressure.

The source entry point is `src/ModifiedNSE.lean`. The coordinate bridge and critical norm proofs are in `src/ModifiedNSE/NativeAssembly.lean` and `src/ModifiedNSE/HalfNorm.lean`. The bundled quotient-torus sources come from the v0.2.2 partial-fix2 chain. The included Lean files contain neither revision digests nor hash-prefixed commands.
