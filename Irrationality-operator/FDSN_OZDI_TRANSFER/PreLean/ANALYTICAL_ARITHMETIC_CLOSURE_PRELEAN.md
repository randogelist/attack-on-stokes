# OZDI analytical-arithmetic closure — PreLean specification

Branch: main  
Target: `OZDI_ANALYTICAL_ARITHMETIC_CLOSURE`  
Mode: PreLean  
Status: source prepared; native verification pending  
Default targets: unchanged

## 1. Checkpoint meaning

This is the parent checkpoint above P-admission. It is not a new numerical theorem and does not replace the canonical P-functional.

- P-admission is the convergence node: relation-sensitive analytic and arithmetic information must force the P-functional boundary receiver.
- `OZDI_ANALYTICAL_ARITHMETIC_CLOSURE` is the larger synthesis task: derive that receiver from the combined FDSP2, FDSN, principal AHVRPNT and RH/cofinal-QQRH framework.
- OZDI remains the downstream numerical endpoint.

The PreLean module exposes the exact composition into the existing receiver, while keeping the parent synthesis proposition open. It does not assume PFA, BoundaryBounded, FunctionalAnnihilation or OZDI as an input.

## 2. Revised minimal framework responsibilities

| Framework | Minimal output needed here | Not required as an extra assumption |
|---|---|---|
| FDSP2 | Prime-row independence for one selected positive-dilation slice | Full continuum-dilation theorem or full differential hypertranscendence as a separate CX |
| FDSN | Prime derivations, Leibniz and coefficient extraction | A second arithmetic-independence axiom |
| AHVRPNT | Principal prime-power moment / zero-counting reconstruction | Full characterwise AHVR if only the principal channel is used |
| RH / cofinal QQRH | Principal zero geometry and unbounded angular-scale representation | Treating RH and cofinal QQRH as independent logical strength |

## 3. FDSP2 common-factor transfer

Fix an admissible weight `A_c` and `t₀>0`. On the selected Jet slice

    h = 2k+3,  t=t₀,  m=m,  l=0,  χ=1,

the FDSP2 prime coefficient has the form

\[
R_{k,m}^{(t_0)}(p)=A_c(t_0/p^2)\frac{(-\log p)^m}{p^{2k+3}}.
\]

Thus

\[R_{k,m}^{(t_0)}(p)=w(p)q_{k,m}(p),\qquad
w(p)=A_c(t_0/p^2),\quad
q_{k,m}(p)=\frac{(-\log p)^m}{p^{2k+3}}.\]

The factor depends on the prime but not on `(k,m)`. A finite relation among the `q` rows, multiplied pointwise by `w(p)`, is a relation among the FDSP2 rows. Therefore

\[
\operatorname{LI}_{\mathbb C}\{R_{k,m}^{(t_0)}|_{\mathbb P}\}
\Longrightarrow
\operatorname{LI}_{\mathbb C}\{q_{k,m}|_{\mathbb P}\}.
\]

Correction to the earlier argument: this direction does not require `w(p)≠0`; it only uses that the same scalar multiplies every row at a fixed prime. Positivity of `A_c` is available from the FDSP2 weight construction, but is not needed for this implication.

Lean interface:
- `FDSP2PrimeRowSlice.ozdiJet` and `ozdiJetRow` encode the exact selected jet labels.
- `fdsp2_ozdi_deformed_rows_independent` restricts the existing `FDSN_ARITHMETICS_FDSP2_PRIME_ROWS` theorem to that injective subfamily.
- `SelectedSliceWeightIdentity` records the remaining exact coefficient identity.
- `linearIndependent_of_common_prime_factor` transfers the selected deformed-row LI to the ordinary OZDI rows once that identity is proved.
- `ozdi_prime_rows_independent_of_fdsp2_slice` is the conditional transfer theorem.

Thus the full FDSP2 theorem restriction is already represented by a source theorem composition. Only the complex-log/cpow common-factor identity remains as the selected-slice adapter proof.
## 4. FDSN intertwining is already present as a source endpoint

The prime-lift source supplies

\[
D_p(G_P)(1)=b_P(p-1),
\]

through `primeDerivation_eq_ozdiCoefficient`. This is the exact FDSN-to-P-functional coefficient identity. It is reused rather than reconstructed in the new checkpoint.

Evidence correction: `FDSN_ARITHMETICS/PRELEAN_AUDIT.md` records native execution as NOT PERFORMED. Treat these declarations as source donors until their exact current source revision has a matching worker receipt.

## 5. Principal AHVRPNT donor — exact scope

The identified principal endpoint is

    AHVR.principal_zeroCountingMeasure_from_primePowerMoments

with the source signature

    ∀ f : C_c(ℝ,ℝ),
      Tendsto (fun X => weightedStatistic
        (fun t => (primeMomentResponse principal (width X) t).re) f)
        atTop (𝓝 (zeroStatistic principal f)).

This principal theorem is distinct from the full characterwise theorem

    zeroCountingMeasure_from_primePowerMoments (hAHVR : ArithmeticHilbertVectorResolvent) ...

which takes full AHVR as an explicit input. The principal theorem uses the separately constructed principal witness. Do not silently replace the principal result by the stronger full-AHVR hypothesis.

The principal reconstruction is a source donor to be attached in the proof of the synthesis checkpoint. It is not currently imported into the OZDI PreLean Lake target. Its measure convergence alone does not yet imply the required P-dependent square-boundary estimate; an exact transform/measure adapter is still needed.

## 6. RH and cofinal QQRH

The inputs remain

\[\mathrm{RH},\qquad
\mathrm{CofinalQQRH}:=\forall M>0\;\exists m\ge M:\mathrm{QQRH}(m).\]

The repository identifies RH with cofinal-slope QQRH. They are two interfaces to the same zero-location content. In the synthesis, RH is the classical analytic input and the selected cofinal sequence is the scale-indexed representation used to organize estimates. They must not be counted as independent conjectural strength.

## 7. Parent synthesis target and receiver

The Lean parent target is:

    OZDI_ANALYTICAL_ARITHMETIC_CLOSURE : Prop

whose current formal contract is that each framework input package yields the canonical `CX01OZDI.BoundaryBounded` receiver.

The downstream reduction is already assembled:

1. `BoundaryBounded` plus the existing scaled-boundary estimate and coefficient summability gives every `coefficient P n = 0` for each numerical relation `P`.
2. Hence `PFunctional P z = 0` for every `z`.
3. This gives `FunctionalAnnihilation`.
4. The existing `ozdi_iff_functionalAnnihilation` receiver gives `OZDI.Statement`.

The theorem `ozdi_of_analytical_arithmetic_closure` is this downstream composition. It does not prove the parent synthesis proposition.

## 8. Exact open sub-obligations

| ID | Obligation | Status |
|---|---|---|
| AAC-01 | Prove `SelectedSliceWeightIdentity` by unfolding the exact FDSP2 mixed coefficient at l=0 and matching the OZDI row | PreLean adapter open |
| AAC-02 | Reuse FDSN `D_p(G_P)(1)=b_P(p-1)` with the same coefficient/index conventions | Source donor; native status UNKNOWN |
| AAC-03 | Attach the principal AHVRPNT reconstruction package and its actual definitions | External source integration open |
| AAC-04 | Identify the P-gradient prime-power transform with the principal AHVRPNT statistic/moments | Mathematical bridge open |
| AAC-05 | Use RH/cofinal angular scales to obtain the uniform contour/truncation control needed by that transform | Mathematical bridge open |
| AAC-06 | Derive `BoundaryBounded` for every numerical relation without assuming PFA/OZDI | Main parent synthesis WX |

AAC-06 is not to be relabelled as a CX. It is the theorem being pursued.

## 9. Files

- `PreLean/Framework/AnalyticalArithmeticClosure.lean` — common-factor transfer, framework inputs, parent target and PFA/OZDI composition.
- `PreLean/Framework/main.lean` — opt-in root.
- `PreLean/Framework/AdmissionCheck.lean` — `#check` and `#print axioms` audit.
- `BKQRH_OZI/lakefile.toml` — new opt-in library `OZDIAnalyticalArithmeticClosure`; default target unchanged.

## 10. Evidence boundary

- Historical native work-pass evidence for the structural OZDI/PFA receiver applies only to its exact recorded source commit and target.
- FDSP2 README reports an earlier R4 work pass, but its current `main.lean` says it has not been submitted; current revision status is UNKNOWN until the receipt is reconciled.
- FDSN audit says native execution NOT PERFORMED.
- AHVRPNT principal theorem has an identified source signature and endpoint audit record, but is not imported into this target.
- New common-factor adapter and checkpoint root are PREPARED / UNVERIFIED.
- No worker submission or Lean execution is claimed.

Remaining WX endpoints: UNKNOWN

## 11. Exact FDSP2 source restriction (2026-12-18)

The previous abstract FDSP2PrimeRowDonor contract has been replaced by
a restriction of the existing source theorem.

Source declarations:
- FDSP2_HYPERTRANSCENDENCE.Spine.Family.twistedRow
- NumberTheory.FrontdoorSpecialisation2.FDSNArithmetics.FDSN_ARITHMETICS_FDSP2_PRIME_ROWS
- underlying Hyper.prime_rows_independent

The source theorem proves linear independence of the full twistedRow
family on Nat.Primes. The new module restricts it through the injective
index map:
  (k,m) ↦ Jet(h=2*k+3, t=t₀, m=m, l=0), with t₀>0.

New module:
  PreLean/Framework/FDSP2PrimeRowSlice.lean

Derived source theorem:
  fdsp2_ozdi_deformed_rows_independent

This is a genuine theorem composition from the existing FDSP2/FDSN
source endpoint; it does not introduce a new prime-row CX.

The transfer to the ordinary OZDI row
  (-log p)^m / p^(2*k+3)
still requires SelectedSliceWeightIdentity:
  twistedRow(selectedJet,p)
    = weightFunction(t₀/p²) * ozdiArithmeticRow(k,m,p).

The factor is common to every (k,m) coordinate at a fixed prime.
The generic common-factor lemma then transfers LI to the ordinary rows.
The exact identity is expected by unfolding mixedCoeff at l=0, untwisted
twist, and the OZDI row definition, but its complex-log and complex-power
casts have not been checked by Lean. It remains a concrete adapter proof,
not a conjectural arithmetic input.

The parent Inputs structure now records the actual FDSP2 parameters
(base, admissible code, positive dilation) and this exact slice identity.
It no longer asks for an abstract donor theorem unrelated to the repository
source.

## 12. Exact AHVRPNT principal donor and limitation

The identified AHVRPNT source revision is
03d04eadf1a3f54943ee2020a54492f552deaab7.

Principal theorem:
  AHVR.principal_zeroCountingMeasure_from_primePowerMoments

Its exact output is weak convergence of the principal weighted prime-moment
response against every compactly supported continuous real test function:
  weightedStatistic (fun t =>
    (primeMomentResponse principal (width X) t).re) f
  → zeroStatistic principal f.

The same source contains:
- primePowerMoment_summable_norm;
- eulerGerm_iteratedDeriv_eq_primePowerMoment;
- hasSum_primeMomentResponse;
- primeMomentResponse_eq_taylorResponse;
- principal_zeroCountingMeasure_from_continuedPrimePowers.

Important scope distinction:
- the general character theorem zeroCountingMeasure_from_primePowerMoments
  takes hAHVR : ArithmeticHilbertVectorResolvent;
- the principal theorem has no explicit full-AHVR parameter and uses
  principal_character_ahvr / the principal xi witness.

This principal weak-convergence theorem is the correct donor to investigate
first. It does not, by its signature alone, yield a P-dependent estimate
for H_P near p². A new transform must identify the P-gradient prime-power
combination with a test functional of the actual weightedStatistic and
show that the limiting zero statistic controls the square-boundary
receiver. No such adapter is claimed yet.

## 13. Corrected checkpoint status

- Derived from existing source theorem: FDSP2 full prime-row LI restricted
  to the selected OZDI jet slice.
- Concrete adapter open: selected-slice common-factor identity.
- Existing FDSN source identity: D_p(G_P)(1)=coefficient(P,p-1), source
  declaration in FDSN_OZDI_PRIME_LIFT; native execution remains UNKNOWN
  according to the FDSN PRELEAN_AUDIT.
- Principal AHVRPNT source donor identified exactly; package integration
  and P-gradient test-function adapter open.
- Parent synthesis remains open: derive BoundaryBounded for each numerical
  relation from the combined inputs without assuming PFA/OZDI.

No native Lean build or worker result covers these new files.

## 14. AHVRPNT package-integration gate

The repository's LeanCutout/README.md records that the 16-module AHVRPNT source closure is present, but three direct imports AHVRAssembly, AHVRBuild and AHVRCharacter come from the separate path dependency ../../ahvr-4330-v1/project. The exact Git revision of that dependency was not recovered. The AHVRPNT source files have not yet been integrated into the BKQRH_OZI Lake package.

Therefore do not add a guessed Lake require or copy the principal theorem as an axiom. Before a Lean import is added:
1. recover the exact AHVR donor source revision and path dependency identity;
2. reconcile its Lean 4.33.0 and Mathlib pins with the OZDI package;
3. compile the principal witness and AHVRPNT source closure on the authorized E worker;
4. import the actual principal_zeroCountingMeasure_from_primePowerMoments declaration;
5. only then build the P-gradient test-function adapter.

The current PreLean checkpoint records the donor signature and its exact limitation; it does not pretend the theorem is already imported.
## 15. Principal AHVR moment adapter (PreLean refinement)

New module: `PreLean/Framework/AHVRMomentAdapter.lean`.

It introduces `PrincipalAHVRMomentData`, whose `moment` field is the principal AHVR logarithmic prime-power moment family and whose `moment_eq_dirichlet` field records the exact absolutely convergent Dirichlet-series identity:

\[M_r(s)=\sum_{n\ge0}\operatorname{LSeries.term}\bigl(n\mapsto(\log n)^r\Lambda(n)\bigr)(s,n),\quad \Re s>1.\]

The P-gradient transform is defined directly from the existing OZDI coefficient:

\[T_P(s)=\sum_{n\ge0}\operatorname{LSeries.term}\bigl(n\mapsto\Lambda(n)\,\operatorname{coefficient}(P,n-1)\bigr)(s,n).\]

The matching finite moment combination is

\[\mathcal M_P(s)=\sum_{(k,m)\in\operatorname{vars}(P)}\partial_{k,m}P(X)(-1)^m M_m(s+2k+3).\]

The exact adapter obligation `PGradientMomentReconstruction` is

\[\mathcal M_P(s)=T_P(s),\qquad \Re s>1.\]

This identity is the correct bridge between the AHVRPNT principal moments and the P-functional coefficient sequence. Its proof should use the finite sum over P.vars, `coefficient P (n-1)`, the identity `(n-1)+1=n`, and the LSeries term convention. The sign `(-1)^m` converts the AHVR moment's `log(n)^m` into the P-gradient's `(-log(n))^m`.

Crucial correction: `RelationImpliesMomentAnnihilation` is kept separate. It asserts that a numerical relation forces the whole finite moment combination to vanish on the half-plane. The AHVR Euler-germ identity and weak zero-measure convergence do not establish this relation-sensitive implication by themselves. This remains the actual P-admission content, not a consequence silently built into the moment adapter.

The parent `Inputs` structure now carries `principalMoments` and `momentReconstruction` explicitly. These are source-adapter data requirements; they are not axioms, and the actual AHVRPNT package import remains blocked on recovering the external AHVR dependency revision.

No native Lean execution or worker verification has been performed for this refinement.
## 16. Finite AHVR moment reconstruction split

New module: `PreLean/Framework/AHVRMomentInterchange.lean`.

The finite-sum-to-Dirichlet-series adapter is split into two smaller obligations:

- `PGradientPointwiseTermIdentity`: for each P, s and n, the finite sum of shifted principal moment summands equals the single L-series summand with coefficient `vonMangoldt(n) * coefficient P (n-1)`. This is the exact algebraic conversion involving `Real.log` versus `Complex.log`, the shift `(2*k+3)`, and `(n-1)+1=n`.
- `PGradientFiniteMomentInterchange`: interchange the finite sum over `P.vars` with the infinite prime-power sum. This is a finite Fubini step, justified from finite support and absolute convergence of the individual AHVR moments in Re(s)>1.

The theorem `pGradientMomentReconstruction_of_finite_interchange` composes these two obligations to derive `PGradientMomentReconstruction`. The parent `Inputs` now carries these two explicit obligations and derives moment reconstruction through `moment_reconstruction`; it no longer accepts the combined reconstruction identity as one opaque field.

Evidence qualification: `PrincipalAHVRMomentData` is currently an abstract data adapter satisfying the required Dirichlet-series law. The exact source instance `AHVR.PrimeReconstruction.primePowerMoment (1 : DirichletCharacter ℂ 1)` is not yet attached because the AHVRPNT cutout's external dependency revision is unresolved. The module must not be described as importing or verifying the actual AHVR theorem.

The relation-sensitive `RelationImpliesMomentAnnihilation` remains entirely separate and open. The pointwise identity plus finite interchange only identify the P-gradient transform; they do not prove that a numerical relation annihilates it.

No native Lean build or worker result covers these new modules.
## 17. Fubini refinement

The finite interchange is now factored more precisely:

- `PrincipalAHVRMomentData.moment_eq_dirichlet` identifies each abstract principal moment with its logarithmically weighted von-Mangoldt Dirichlet series.
- `PGradientFiniteMomentFubini` is only the finite-index/infinite-series interchange.
- `finiteMomentInterchange_of_fubini` combines the source moment identity with the Fubini obligation to derive `PGradientFiniteMomentInterchange`.
- `pGradientMomentReconstruction_of_finite_interchange` then combines this with `PGradientPointwiseTermIdentity` to derive `PGradientMomentReconstruction`.

The parent `Inputs` now carries `finiteMomentFubini`, not the already-combined interchange statement. Its `moment_reconstruction` theorem derives the combined identity from the moment source law and finite Fubini.

Remaining caveat: `PGradientPointwiseTermIdentity` is still an explicit algebraic adapter obligation. It must be proved with the exact real/complex logarithm, cpow and predecessor-index conversions. `PGradientFiniteMomentFubini` is the standard finite-sum/tsum theorem once individual absolute summability is attached. Neither is the relation-sensitive P-admission theorem.
## 18. Pointwise and finite-Fubini refinement

`AHVRMomentInterchange.lean` now defines the exact unshifted prime-power row function `pGradientRowFunction`. Its index is the L-series index n itself; the P-functional coefficient is recovered at predecessor n-1. This avoids the earlier off-by-one presentation in which the row function was written using n+1 while the moment series was indexed by n.

Derived theorem `singleRowTermIdentity_derived` proves the single-row L-series term identity by the same calculation used in the existing FDSP2 ordinary coefficient theorem: `LSeries.logMul`, `Complex.cpow_add`, `Complex.cpow_neg`, and the sign identity `(-1)^m (log n)^m = (-log n)^m`.

The finite polynomial pointwise identity is reduced to two parts:
- `PGradientPredecessorCoefficientIdentity`: match the unshifted row function with `vonMangoldt(n) * coefficient(P,n-1)`, using `(n-1)+1=n` for n>0 and the zero von-Mangoldt factor at n=0;
- finite linearity `LSeries.term_sum_apply`, which is used in `pointwiseIdentity_of_rowIdentities`.

The parent no longer takes the single-row identity as an input: it uses `singleRowTermIdentity_derived`. The predecessor coefficient identity remains the explicit pointwise arithmetic adapter.

Finite Fubini has also been reduced. `PrincipalMomentSummability` asks only for absolute summability of each individual logarithmic prime-power moment. `finiteMomentFubini_of_summability` applies `Summable.tsum_finsetSum` and scalar summability to derive `PGradientFiniteMomentFubini`. The parent now carries `principalMomentSummability`, not a pre-proved Fubini identity.

Evidence qualification: these are source proof candidates and have not been run on the authorized native worker. The `#print axioms` audit declarations are prepared but have not been executed. The actual AHVRPNT principal moment family still needs to instantiate `PrincipalAHVRMomentData` and `PrincipalMomentSummability` from the exact pinned donor package.
## 19. Predecessor coefficient identity reduced to a direct proof candidate

`AHVRMomentInterchange.lean` now includes `predecessorCoefficientIdentity_derived`.

The row function is indexed at the actual prime-power integer n:

\[r_{P,i}(n)=\mathbf 1_{n>0}(-\log n)^m\Lambda(n)\,\partial_iP(X)\,n^{-(2k+3)}.\]

For n>0, the proof rewrites `(n-1)+1=n`, converts `Complex.log(n)` to the real logarithm, and converts the negative complex power to the reciprocal natural power. For n=0, the von-Mangoldt factor makes both sides zero.

The parent `Inputs` no longer carries `PGradientPredecessorCoefficientIdentity`; `pointwise_moment_reconstruction` composes the derived single-row identity and the derived predecessor identity with `LSeries.term_sum_apply`.

Thus the finite pointwise adapter is now source-derived in the PreLean candidate. The remaining analytic moment input is `PrincipalMomentSummability` plus the actual AHVR principal moment identity, which still needs exact package attachment. The parent synthesis/P-admission theorem remains open.

Native verification has not been run; the proof candidates and their `#print axioms` commands are awaiting the authorized worker.
## 20. Canonical principal moments and derived summability

The parent no longer carries `PrincipalAHVRMomentData` or `PrincipalMomentSummability` as arbitrary input fields.

`canonicalPrincipalMomentData` defines the ordinary principal logarithmic prime-power moments directly by their von-Mangoldt Dirichlet series. This is the canonical arithmetic moment family; it does not yet assert the AHVRPNT spectral zero-measure reconstruction.

`principalMomentTerm` is now defined through `LSeries.logMul^[r]` applied to the von-Mangoldt coefficient sequence. The identity with `Complex.log(n)^r * Λ(n)` is proved by `principalMoment_logMul`.

Summability is derived without an extra hypothesis:
- `vonMangoldt_abscissa_le_one` follows from Mathlib's `ArithmeticFunction.LSeriesSummable_vonMangoldt` for every real argument above one and the abscissa characterization;
- `principalMomentSummability_derived` uses `LSeries.absicssaOfAbsConv_logPowMul` to preserve the abscissa under logarithmic multiplication, then `LSeriesSummable_of_abscissaOfAbsConv_lt_re` and `summable_norm_iff`;
- `finiteMomentFubini_of_summability` now discharges the finite/infinite interchange.

The parent `Inputs` no longer includes moment data or moment summability. `moment_reconstruction` is derived using `canonicalPrincipalMomentData` and `principalMomentSummability_derived`.

Scope: this removes the convergence assumption from the PreLean parent. It does not replace AHVRPNT's separate principal zero-counting-measure reconstruction. That spectral theorem remains a donor for the later boundary synthesis, and its external package dependency still needs to be pinned and attached.

Native verification remains pending; these source derivations have not been run on the authorized E worker.
## 21. Dirichlet coefficient recovery downstream of P-admission

New module: `PreLean/Framework/MomentPrimeRecovery.lean`.

The P-gradient transform is now explicitly the L-series of

    pGradientDirichletCoeff P n = Λ(n) * coefficient(P,n-1).

Using the derived summability of the P-gradient coefficient sequence at s=2 and Mathlib's `LSeries.eq_of_LSeries_eventually_eq`, the new theorem

`dirichletCoeff_zero_of_relation_moment_admission`

proves that relation-sensitive moment annihilation on Re(s)>1 forces every positive Dirichlet coefficient to vanish.

At primes, `vonMangoldt_apply_prime` and positivity of `Real.log p` remove the von-Mangoldt factor, giving `coefficient_zero_at_prime_of_relation_moment_admission`.

Then `PrimeRowsIndependent` and the existing `coefficient_at_prime_predecessor` identity force the entire evaluated polynomial gradient to vanish. The minimal-relation receiver gives

`ozdi_of_relation_moment_admission`.

The parent framework now exposes `ozdi_of_moment_admission`: it supplies the derived canonical moment reconstruction and selected FDSP2/FDSN prime-row receiver, leaving only the relation-sensitive `RelationImpliesMomentAnnihilation` premise.

This is a cleaner downstream P-admission route than first proving global square-boundary boundedness: the analytic/arithmetic synthesis can target the open-half-plane moment annihilation directly. It does not reduce the difficulty of proving that relation-sensitive premise; it makes the exact required output explicit.

## 22. Correction to moment source responsibilities

Principal logarithmic moment summability is now derived from Mathlib's unconditional von-Mangoldt L-series convergence and invariance of the abscissa under `LSeries.logMul`. It is no longer an AHVRPNT input.

AHVRPNT's distinct contribution remains the principal spectral/zero-counting reconstruction and the Taylor-response identification. That source must be attached only where it is used to prove relation-sensitive moment annihilation or the boundary receiver; it is not needed to establish basic absolute convergence of the moments.

Native Lean verification remains pending for all newly added modules.
## 23. RH + cofinal QQRH moment-admission interface

`MomentPrimeRecovery.lean` now distinguishes the generic receiver from the actual two-input research obligation.

`RHQQRHImpliesMomentAnnihilation D` is the explicit open statement:

    RH ∧ CofinalQQRH ->
      for every numerical relation P,
      the canonical principal P-gradient moment combination
      vanishes for every s with Re(s)>1.

`ozdi_of_RH_cofinal_moment_admission` composes that obligation with:
1. the derived principal moment reconstruction;
2. the derived absolute convergence of the P-gradient Dirichlet series;
3. uniqueness of convergent L-series coefficients;
4. nonvanishing of Λ(p) at primes;
5. the FDSN/FDSP2 prime-row independence receiver;
6. the existing minimal-relation argument.

The parent theorem `ozdi_of_moment_admission` now supplies its own `Inputs.classicalRH` and `Inputs.cofinalQQRH` to this receiver. Thus the remaining condition is visibly the RH/cofinal-QQRH-to-moment-annihilation bridge, not an unconditional opaque `RelationImpliesMomentAnnihilation` premise.

Important: this is a conditional composition. `RHQQRHImpliesMomentAnnihilation` remains open and is the upstream P-admission target. The coefficient-recovery leg is not being presented as a proof of that input.
## 24. Parent checkpoint target recalibrated

`OZDI_ANALYTICAL_ARITHMETIC_CLOSURE` now targets the direct P-admission output:

    ∀ I : Inputs, RHQQRHImpliesMomentAnnihilation canonicalPrincipalMomentData

That is: for each framework input package, RH and cofinal QQRH must establish that every numerical relation annihilates the canonical principal P-gradient moment combination on Re(s)>1.

The former global `BoundaryBounded` formulation is retained separately as `OZDI_BOUNDARY_CLOSURE`. It remains an alternative, stronger receiver route, not the definition of the main parent checkpoint.

`ozdi_of_analytical_arithmetic_closure` now uses the direct moment-to-prime coefficient recovery theorem. The downstream chain is therefore:

    RH + cofinal QQRH
      -> relation-sensitive principal moment annihilation
      -> vanishing Dirichlet coefficients
      -> vanishing prime P-coefficients
      -> zero evaluated gradient by FDSP2/FDSN prime-row independence
      -> contradiction with a nonzero minimal relation
      -> OZDI.

The main open theorem is still the first arrow. The coefficient recovery and prime-row receiver are the downstream PreLean composition.
## 25. Scope correction: admission is relative to each selected input package

The parent no longer asks for `RHQQRHImpliesMomentAnnihilation` uniformly over every possible RH and cofinal-QQRH witness. That would be unnecessarily strong.

It now defines `MomentAdmissionFromFrameworkInputs I`, where `I` already contains its selected classical RH and cofinal QQRH witnesses:

    ∀ P, Relation(P) -> ∀ s, Re(s)>1 ->
      pGradientMomentCombination canonicalPrincipalMomentData P s = 0.

`OZDI_ANALYTICAL_ARITHMETIC_CLOSURE` is exactly `∀ I, MomentAdmissionFromFrameworkInputs I`. The parent receiver supplies the corresponding `selected_prime_rows I` and uses the generic relation-moment coefficient-recovery theorem.

The separate `RHQQRHImpliesMomentAnnihilation` remains available as a stronger reusable interface, but is no longer imposed by the parent target.
## 26. Explicit consumption of the two CX fields

`MomentAdmissionFromFrameworkInputs I` is now typed as an implication from `I.classicalRH` and `I.cofinalQQRH` to relation-sensitive moment annihilation. The parent receiver applies the provider to those exact fields.

This avoids a merely indexed proposition whose conclusion did not formally consume the two hypotheses. The checkpoint's missing arrow is now represented as a genuine two-input implication.