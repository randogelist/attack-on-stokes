# A typed conjectural closure from canonical GP to actual MMSM

Branch: main  
Target: B-Tier  
Status: standalone prepared candidate; outside the registered native work check.

The candidate
[ConjecturalMMSMFiniteSectionClosure.lean](candidates/ConjecturalMMSMFiniteSectionClosure.lean)
gives a concrete conditional equivalence with the actual
BTierLeanTreeMirror.MMSM.MMSM endpoint. Its two new bridge hypotheses
produce finite numerical outputs. They are conjectures about canonical
GP certificates and actual finite trace-section masses. They do not
identify measure-one coverage with admission of a prescribed point.

No axiom is declared. The existing eight-axiom ledger is unchanged.
No current batch source or dependency file is modified.

## 1. The actual native objects

The inspected MMSM Window source defines:

- Windows D: finite-horizon witness types, actual trace maps, and
  trace-preserving shortening.
- Cost W: a natural-valued certificate cost on each horizon witness.
- finiteTraces W c m N: traces of horizon-m witnesses with cost at most N.
- W.allAdmitted: the intersection of all horizon trace images.
- W.Realizes M: the exact equality
  \(M.\mathrm{admitted}=W.\mathrm{allAdmitted}\).

The cost sections are nested in their budget and exhaust the corresponding
horizon image. The existing source theorem window_mass states

\[
\mu(W.\mathrm{allAdmitted})
=\inf_m\sup_N\mu(\mathrm{finiteTraces}(W,c,m,N)).
\tag{1}
\]

It assumes measurability of each finite section and a probability measure.
The actual Common source defines CoverageRoute as
\(\mu(M.\mathrm{admitted})=1\), and FrontierAt as measurability of that
image, its inclusion in ordinary regularity, and its measure being one.
The full actual endpoint is

\[
\mathrm{MMSM}(D,\mu,M)
:\quad\forall i:\mathrm{Case}\ \forall\nu:\mathrm{RealViscosity},
\quad\mathrm{FrontierAt}(\mu_i,M_{i,\nu}).
\tag{2}
\]

The measure is indexed by the dimension/domain case i, not by viscosity,
horizon, or certificate budget. The generic source accepts any supplied
probability measure; its type does not itself enforce the Gaussian law.
The project's intended fixed Gaussian and native model instantiation
must be supplied separately. This candidate preserves the supplied mu
and constructs neither that law nor those native models.

## 2. A new exact finite-section equivalence

Define

\[
\mathrm{FiniteSectionCoverage}(W,\mu,c):
\quad\forall m,\quad
\sup_N\mu(\mathrm{finiteTraces}(W,c,m,N))=1.
\]

The candidate proves

\[
\boxed{
\mathrm{CoverageRoute}(\mu,M)
\Longleftrightarrow
\mathrm{FiniteSectionCoverage}(W,\mu,c)
}
\tag{3}
\]

under the exact hypotheses

~~~lean
(W : Windows D) (mu : Measure D) [IsProbabilityMeasure mu]
(M : Model D) (c : Cost W)
(hS : ∀ m N, MeasurableSet (finiteTraces W c m N))
(R : W.Realizes M)
~~~

The forward direction uses (1) and the probability upper bound: if the
infimum of the horizon suprema is one, every individual supremum is one.
The reverse direction is the existing coverage_of_realization theorem.
Exact Realizes is retained for the equivalence. The more general native
null-gap hypothesis alone supplies a forward coverage route and is not
silently promoted to exact realization or to the reverse implication.

The source also proves the equivalent finite-output characterization

\[
\forall m\ \forall r\in[0,\infty],\quad
r<1\Longrightarrow
\exists N:\quad r<\mu(\mathrm{finiteTraces}(W,c,m,N)).
\tag{4}
\]

The source type of r is ENNReal. No continuity approximation is hidden:
if a supremum were less than one, using that very supremum as r in (4)
would contradict its upper-bound property.

## 3. The canonical finite GP certificate

For the fixed odd-zeta roots, write

\[
\gamma_{k,J,n}
=q_{k,J+1,n}(\rho_{k,J+1,n}-\rho_{k,J,n})>0,
\qquad S_\gamma(t)=1-(1-t)^2-\gamma t^2.
\]

The finite certificate is

\[
\mathrm{GPCheck}(k,B,J,n,t):
\quad\frac B{B+1}<S_{\gamma_{k,J,n}}(t).
\tag{5}
\]

The exact scalar equivalence identifies CZO with

\[
\forall k\ge1\ \forall B\ge1\
\exists J,n\in\mathbb N\ \exists t\in\mathbb Q:
\quad\mathrm{GPCheck}(k,B,J,n,t).
\tag{6}
\]

The degree is n; the original matrix dimension is n+1.
The candidate uses this literal score and the actual canonical roots.
It does not replace (5) with an arbitrary proposition.

## 4. First OPEN bridge: GP certificates extend to actual finite mass

Fix a native budget map in advance:

~~~lean
SectionBudget :=
  Case → RealViscosity → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
~~~

Its arguments are case, viscosity, horizon, odd weight, GP budget, shift,
and degree. Write its value as F(i,nu,m,k,B,J,n).
CanonicalGPToFiniteWindowMass is the precise law

\[
\begin{aligned}
&\forall i,\nu,m\ \forall r<1\
\exists k\ge1\ \exists B\ge1\\
&\qquad\forall J,n,t,\quad
\mathrm{GPCheck}(k,B,J,n,t)
\Longrightarrow
\exists N\le F(i,\nu,m,k,B,J,n):\\
&\hspace{140pt}
r<\mu_i(\mathrm{finiteTraces}(W_{i,\nu},c_{i,\nu},m,N)).
\end{aligned}
\tag{F}
\]

This is a numerical coverage-extension conjecture. The cell, viscosity,
horizon, and target mass threshold are universally quantified. The
canonical weight and budget are chosen before the individual GP
certificate is supplied. The actual output is a finite section with
measured mass above r and a prescribed cost cap.

CZO supplies the requested GP certificate. Thus (F) proves (4) in every
actual cell and horizon, and hence finite-section coverage everywhere.

## 5. Second OPEN bridge: finite mass extracts canonical arithmetic

Fix a canonical depth map

~~~lean
CanonicalDepth := ℕ → ℕ → ℕ → ℕ
~~~

with arguments odd weight, GP budget, and actual native certificate cost.
FiniteWindowMassToCanonicalGP is

\[
\begin{aligned}
&\forall k\ge1\ \forall B\ge1\
\exists i,\nu,m\ \exists r<1\
\forall N,\\
&\qquad
r<\mu_i(\mathrm{finiteTraces}(W_{i,\nu},c_{i,\nu},m,N))
\Longrightarrow\\
&\qquad\exists J,n,t:\quad
J+n+1\le G(k,B,N)
\quad\land\quad\mathrm{GPCheck}(k,B,J,n,t).
\end{aligned}
\tag{R}
\]

An actual native mass test is selected before its finite witness N.
The output is a rational GP witness for the requested canonical weight
and arithmetic budget, within a prescribed degree/shift cap.

If every actual horizon has full finite-section supremum, (4) supplies
the selected mass test. Law (R) then gives (6), hence CZO.
The two laws are separate: (F) gives an implication toward coverage,
and (R) gives an implication toward the arithmetic conjecture.
Neither is asserted as established.

Both laws allow a finite section to have mass exactly one. They do not
multiply a zero native defect by a positive constant and try to dominate
a strictly positive canonical defect.

## 6. The actual closure theorem

In addition to the two OPEN laws, retain these native inputs for every
dimension/domain case and every positive viscosity:

~~~lean
[∀ i, IsProbabilityMeasure (mu i)]
(native : ∀ i nu, NativeSpine (M i nu))
(hA : ∀ i nu, MeasurableSet (M i nu).admitted)
(hS : ∀ i nu m N,
  MeasurableSet (finiteTraces (W i nu) (c i nu) m N))
(R : ∀ i nu, (W i nu).Realizes (M i nu))
~~~

The candidate calls the actual MMSM_of_routes capstone and proves:

~~~lean
CONJECTURE_ZETA_ODD_IFF_ACTUAL_MMSM :
  CONJECTURE_ZETA_ODD ↔ BTierLeanTreeMirror.MMSM.MMSM D mu M
~~~

All the displayed native inputs, F and G, and proofs of (F) and (R) are
arguments of that theorem.
With the separately named canonical-completeness conjecture

~~~lean
hcomplete : IrrationalityToCanonicalAdmission
~~~

it also proves:

~~~lean
ALL_ODD_ZETA_IRRATIONAL_IFF_ACTUAL_MMSM :
  AllOddZetaIrrational ↔ BTierLeanTreeMirror.MMSM.MMSM D mu M
~~~

Write \(\mathcal I_{\mathrm{odd}}\) for the actual all-odd irrationality
goal. The resulting conditional chain is

\[
\boxed{
\mathcal I_{\mathrm{odd}}\ \underset{H_{\rm complete}}{\Longleftrightarrow}\
\mathrm{CZO}
\Longleftrightarrow
\mathrm{CanonicalGPAdmission}
\underset{(F),(R)}{\Longleftrightarrow}
\mathrm{AllFiniteSectionCoverage}
\underset{\rm native,\ measurable,\ realizes}{\Longleftrightarrow}
\mathrm{MMSM}(D,\mu,M).
}
\tag{7}
\]

The native endpoint in (7) is the source's full-mass exact-trace
statement. It is not pointwise global regularity for every prescribed
datum. A nonempty null exceptional set remains permitted. No separate
full GGH/NSE pointwise endpoint is inferred.

The two laws identify exactly which finite arithmetic witness or actual
native mass witness must be produced, and at what permitted cost.

## 7. Dependency and evidence boundary

The standalone source imports

~~~lean
import OddZetaConditional.ConjecturalClosureSpectral
import BTierLeanTreeMirror.MMSM.Frontier
~~~

The inspected AttackOnZeta package currently has no BTierLeanTreeMirror
dependency. A future combined package or explicit additional path
dependency is required to elaborate this candidate. Both inspected
packages use Lean 4.33.0 and mathlib revision
db584cd6d46c92f209a44c0f1c829460d327499d, so their declared pins agree.
This observation is not a dependency-closure work pass.

The source is stored under calibration/candidates and is not imported
by the registered current work-check target. No current dependency
file or staged batch source was changed. A pass of the running target
does not check this candidate.

No axiom declarations or native provider inhabitants are added.
All missing assertions remain ordinary named theorem hypotheses.
The candidate was prepared and statically reviewed without local
Lean/Lake/kernel execution or explicit hashing. It has not been submitted
for compilation. The separate fourteen-node chain has its own immutable
worker-1 request and evidence record; that request does not include this file.

## Inspected actual source interfaces

- [MMSM Window](https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Window.lean): finiteTraces, finiteTraces_exhaust, window_mass, coverage_of_realization.
- [MMSM Common](https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Common.lean): Model, NativeSpine, CoverageRoute, FrontierAt.
- [MMSM Frontier](https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/B-Tier-Lean-Tree-Mirror/BTierLeanTreeMirror/MMSM/Frontier.lean): actual MMSM and MMSM_of_routes.
- [Native package configuration](https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/B-Tier-Lean-Tree-Mirror/lakefile.toml): declared mathlib dependency.
- [Native toolchain](https://github.com/randogelist/attack-on-stokes/blob/53305836bc92a68b2f8bb0c1341a8a2545462ce8/B-Tier-Lean-Tree-Mirror/lean-toolchain): Lean version.
