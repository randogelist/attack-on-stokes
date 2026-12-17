# PS-B1.2 — constants and rational independence (prelean)

Status: PRELEAN DESIGN; PS-B1.1 remains in native CI admission/diagnostic state.  
Target: PARTIAL_SCHANUEL.  
Toolchain: Lean 4.33.0 / pinned Mathlib db584cd6d46c92f209a44c0f1c829460d327499d.

## 1. Exact objective

Let U=D_rho be the connected open half-plane and K=MeromorphicOn.FunctionRing ℂ ℂ U from PS-B1.1, with induced derivation D.

Prove the constant-field identity:

  {a : K | D a = 0} = algebraMap ℂ K '' Set.univ.

Then prove that the selected FDSP₂ branch elements f_k are Q-linearly independent modulo constants:

  (∀ q : I → ℚ, (∑ k, (q k) • f_k) ∈ ℂ) → ∀ k, q k = 0,

for every finite index set I, where ℂ is embedded as the constant subfield of K.

## 2. Constants: proof route

Take a∈K with D(a)=0 and choose a meromorphic representative f on U.

1. The equality D(a)=0 says `deriv f =ᶠ[codiscreteWithin U] 0`.
2. `MeromorphicOn.analyticAt_mem_codiscreteWithin` supplies points where f is analytic; choose x∈U with `AnalyticAt ℂ f x`.
3. Since f is meromorphic on U and analytic at x, `MeromorphicOn.eventually_analyticAt` plus openness of U gives a neighborhood V⊂U on which f is analytic. The derivative is analytic on V by `AnalyticOnNhd.deriv_of_isOpen`.
4. The germ equality D(a)=0 gives frequent zeros of `deriv f` in every sufficiently small punctured neighborhood of x. Apply the analytic isolated-zero theorem (`AnalyticAt.frequently_eq_iff_eventually_eq`, or the equivalent pinned analytic identity lemma) to obtain `deriv f=0` on a neighborhood of x.
5. Use `IsOpen.exists_is_const_of_deriv_eq_zero` on a small connected ball V to obtain c∈ℂ such that f=c on V.
6. The meromorphic function f-c therefore has order ⊤ at a point of U. The pinned connected-order theorem `MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem` implies its order is ⊤ at every point of U. By `meromorphicOrderAt_eq_top_iff` and `mem_codiscreteWithin_iff_forall_mem_nhdsNE`, f-c is zero along `codiscreteWithin U`.
7. Hence a equals the constant germ c in K.

Conversely, every constant germ has derivative zero by `deriv_const`. This proves the constant-field identity.

## 3. Alternative shorter formal route

If Mathlib's exact `AnalyticAt.frequently_eq_iff_eventually_eq` and `IsOpen.exists_is_const_of_deriv_eq_zero` signatures fit the chosen neighborhood, use them directly. The latter is in `Mathlib.Analysis.Calculus.MeanValue` and states that a differentiable function with zero derivative on a connected open set is constant there.

Do not replace the analytic-neighborhood step by an assertion that a meromorphic function is analytic everywhere. Meromorphic functions can have isolated poles; use the local analyticity conclusion around a point where the function is already analytic.

## 4. Rational independence modulo constants

Let I be finite and suppose

  ∑ k∈I, (q k) • f_k = c in K

for q k∈ℚ and c∈ℂ.

Representatives of all f_k are holomorphic on U. The equality in K means the holomorphic difference is zero along `codiscreteWithin U`. The identity theorem for analytic functions on the preconnected domain U then upgrades this to equality on U.

Thus the corresponding right-half-plane germs satisfy the same relation. The existing FDSP₂ theorem `branchGerms_independent` gives algebraic independence over ℂ, hence in particular excludes any nonzero ℚ-linear polynomial relation. Therefore all q k=0.

Important: the transfer is not merely injectivity of arbitrary function germs. It uses analyticity on the common connected domain and the identity theorem to pass from codiscrete equality to equality of analytic functions.

## 5. Formal dependencies

- PS-B1.1: field K, embedding of constants, induced derivation.
- `MeromorphicOn.analyticAt_mem_codiscreteWithin`.
- `MeromorphicOn.eventually_analyticAt`.
- `AnalyticOnNhd.deriv_of_isOpen`.
- `AnalyticAt.frequently_eq_iff_eventually_eq` (exact pinned signature to be checked).
- `IsOpen.exists_is_const_of_deriv_eq_zero` from `Mathlib.Analysis.Calculus.MeanValue`.
- `MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected`.
- `meromorphicOrderAt_eq_top_iff` and `mem_codiscreteWithin_iff_forall_mem_nhdsNE`.
- Existing FDSP₂ `branchGerms_independent` theorem.

## 6. Status boundary

PS-B1.2 is not closed. Its derivation depends on PS-B1.1's actual field and derivation source. This document is a proof plan only; no Lean source, CI request, or `!=!` signal is claimed for PS-B1.2.

## API correction

Use `MeromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall_mem` with `IsConnected U` to propagate one finite-order point to all points. The earlier theorem spelling `meromorphicOrderAt_ne_top_of_isPreconnected` is not present in the pinned Mathlib 4.33 source.
