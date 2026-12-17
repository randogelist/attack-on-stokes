# PS10 — constant field of the actual meromorphic differential field

Status: PRELEAN IN PROGRESS; not yet admissible.
Depends on: PS04, PS05, PS09.
Pinned foundation: Lean 4.33.0 / Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

## Target

For U = branchDomain rho and K = MeromorphicOn.functionRing ℂ ℂ U with derivative D from DifferentialField_uncompiled, prove

  D a = 0 ↔ ∃ c : ℂ, a = algebraMap ℂ K c.

The right-to-left implication follows because D is a ℂ-derivation. The substantive direction is that a meromorphic function with zero derivative germ is constant as a meromorphic germ on connected U.

## Proof route

Choose a meromorphic representative f of a. The equality D a=0, together with the representative-compatibility theorem, gives

  deriv f =ᶠ[codiscreteWithin U] 0.

The actual domain is preperfect and its codiscrete filter is nontrivial (PS09). Hence the set of points where f is analytic is nonempty: use MeromorphicOn.analyticAt_mem_codiscreteWithin and Filter.Eventually.exists.

Choose x∈U with AnalyticAt ℂ f x. At x, f is analytic on some neighborhood. Its derivative is analytic there. From the codiscrete germ equality and mem_codiscreteWithin_iff_forall_mem_nhdsNE, deriv f vanishes eventually in the punctured neighborhood of x. Apply the pinned theorem

  AnalyticAt.frequently_zero_iff_eventually_zero

to conclude deriv f=0 on a full neighborhood of x.

Shrink to an open ball B around x contained in U and in the analytic neighborhood. The derivative is analytic on B. The analytic identity principle AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (or the pinned equivalent eqOn_zero_of_preconnected_of_eventuallyEq_zero) propagates deriv f=0 from the neighborhood of x to all of B. The ball is convex, hence preconnected. Then

  IsOpen.exists_is_const_of_deriv_eq_zero

gives a constant c with f=c on B.

Set g=f-c. It is meromorphic on U and has order ⊤ at x because it vanishes on a neighborhood of x. The pinned meromorphic connected-order theorem

  MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem

shows that if g had finite order at any point, it would have finite order at every point, contradicting order ⊤ at x. Therefore meromorphicOrderAt g y = ⊤ for every y∈U. By meromorphicOrderAt_eq_top_iff and mem_codiscreteWithin_iff_forall_mem_nhdsNE, g=0 along codiscreteWithin U.

Thus f and the constant c define the same element of K, so a is the constant c.

## Exact API facts inspected

- MeromorphicOn.analyticAt_mem_codiscreteWithin — available in pinned Mathlib.Analysis.Meromorphic.Basic.
- AnalyticAt.frequently_zero_iff_eventually_zero — available in pinned Mathlib.Analysis.Analytic.IsolatedZeros; it converts frequent zeros on 𝓝[≠] x to eventual zero on 𝓝 x.
- AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq / eqOn_zero_of_preconnected_of_eventuallyEq_zero — identity principle in pinned Mathlib.Analysis.Analytic.IsolatedZeros.
- IsOpen.exists_is_const_of_deriv_eq_zero — available in pinned Mathlib.Analysis.Calculus.MeanValue.
- MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem — available in pinned Mathlib.Analysis.Meromorphic.Order.
- meromorphicOrderAt_eq_top_iff — used in the existing meromorphic field construction.
- mem_codiscreteWithin_iff_forall_mem_nhdsNE — available in pinned Mathlib.Topology.DiscreteSubset.

## Formalization hazards

1. Do not claim f is analytic on all U; meromorphic f may have poles. Construct a ball around an analytic point.
2. Keep the two filters distinct: the codiscrete equality gives eventual equality on punctured neighborhoods; the analytic isolated-zero theorem upgrades it to a full neighborhood.
3. The meromorphic order propagation theorem is connected-domain sensitive and requires IsConnected U.
4. The proof concludes equality in the meromorphic germ field, not pointwise equality of chosen representatives at every point.
5. The proof must use the exact derivative representative-compatibility lemma from PS05.

## Status

The mathematical route is complete on paper, with exact pinned theorem names identified. The Lean proof still requires the explicit neighborhood/ball construction and the analytic identity-principle application. Do not mark PS10 PRELEAN ADMISSIBLE until that construction is written and statically checked. No CI request or closure signal.
## 7. Implemented prelude lemmas

`ConstantFieldPrelude.lean` now provides:

- `meromorphicDeriv_eq_zero_iff`: D(a)=0 iff the derivative of the selected meromorphic representative vanishes along `codiscreteWithin U`.
- `exists_analytic_point`: every meromorphic representative has at least one analytic point in U, using `analyticAt_mem_codiscreteWithin`, `self_mem_codiscreteWithin`, and nontriviality of the filter.
- `deriv_eventually_zero_nhdsNE`: codiscrete derivative vanishing restricts to punctured-neighborhood vanishing at every point of the open domain. It uses `mem_codiscreteWithin_iff_forall_mem_nhdsNE` and the openness of U.
- `deriv_eventually_zero_nhds`: at an analytic point, punctured-neighborhood derivative zeros upgrade to full-neighborhood zeros by `AnalyticAt.deriv` and `AnalyticAt.frequently_zero_iff_eventually_zero`.

These declarations reduce the analytic core to the local ball construction.

## 8. Remaining local ball construction

Given x from `exists_analytic_point`, use the pinned theorem `AnalyticAt.exists_ball_analyticOnNhd` to obtain r₁>0 with f analytic on `Metric.ball x r₁`. The previous lemma gives `∀ᶠ z in 𝓝 x, deriv f z=0`; use `Metric.mem_nhds_iff` to obtain r₂>0 on which the derivative is zero. Since U is open, obtain r₃>0 with `Metric.ball x r₃ ⊆ U`. Set r to a positive minimum (for example `min r₁ (min r₂ r₃) / 2`).

On B=Metric.ball x r:
- f is analytic and hence differentiable on B;
- deriv f is zero on B;
- B is open and convex, hence preconnected.

Apply `IsOpen.exists_is_const_of_deriv_eq_zero` to obtain c with f=c on B. Then use the connected meromorphic-order propagation argument in §2 to prove f-c is zero as a codiscrete germ on all U.

API note: inspect the exact pinned `Metric.mem_nhds_iff` direction when writing the radius extraction; do not assume the ball inclusion orientation. This is the remaining implementation step before PS10 can be called PRELEAN ADMISSIBLE.
## 9. Completed local-to-global Lean candidate

`ConstantFieldPrelude.lean` now implements the complete generic implication:

  meromorphicDeriv a = 0 → a is represented by a complex constant.

The proof is factored into:

1. `exists_local_constant_of_deriv_eventually_zero`: extracts three metric radii (analyticity, derivative vanishing, and containment in U), takes a positive minimum, and applies `IsOpen.exists_is_const_of_deriv_eq_zero` on the resulting convex ball.
2. `meromorphic_eq_const_of_local_eq`: subtracts the local constant, obtains infinite meromorphic order at the center from local vanishing on a punctured neighborhood, propagates infinite order to every point using `MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem`, then converts pointwise punctured-neighborhood vanishing into codiscrete germ equality.
3. `exists_const_of_meromorphicDeriv_eq_zero`: combines the representative derivative-zero equivalence, existence of an analytic point, punctured-to-full neighborhood zero upgrade, local constancy, and global meromorphic identity.
4. `branchMeromorphicDeriv_constant_field`: instantiates the result on the actual FDSP₂ half-plane using the connectedness and codiscrete-filter hypotheses from PS09.

### Filter correction

`meromorphicOrderAt_eq_top_iff` is a punctured-neighborhood characterization, not a full-neighborhood characterization. The implementation explicitly restricts the local full-neighborhood zero to `𝓝[≠] x`, and uses the resulting punctured-neighborhood conclusion directly in `mem_codiscreteWithin_iff_forall_mem_nhdsNE`. This is necessary for the pinned Mathlib 4.33 API and avoids a filter-direction error.

### Static API audit

The exact pinned 4.33 source was inspected for `Metric.mem_nhds_iff`, `Metric.ball_subset_ball`, `convex_ball`, `AnalyticOnNhd.differentiableOn`, `AnalyticAt.deriv`, `IsOpen.exists_is_const_of_deriv_eq_zero`, `meromorphicOrderAt_eq_top_iff`, and `MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem`.

Assessment: **PRELEAN ADMISSIBLE** for a scoped native check of `PARTIAL_SCHANUEL.ConstantFieldPrelude`. The Lean implementation is complete on paper and its used API signatures have been inspected against the pinned source. Native elaboration remains the next evidence gate; no closure signal is issued before the worker result.