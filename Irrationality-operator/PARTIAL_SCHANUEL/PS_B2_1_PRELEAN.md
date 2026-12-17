# PS-B2.1 — discrete and countable zero sets (prelean)

Status: PRELEAN DESIGN.  
Target: PARTIAL_SCHANUEL.  
Domain: connected open half-plane Dρ⊂ℂ.

## 1. Exact endpoint

For every nonzero analytic function g on a neighborhood of Dρ, prove

  {z ∈ Dρ | g z = 0}.Countable.

Equivalently, the zero set is discrete in Dρ and countable as a subset of ℂ.

## 2. Pinned Mathlib route

The pinned Mathlib 4.33 source contains:

- `AnalyticAt.eventually_eq_zero_or_eventually_ne_zero` in `Mathlib.Analysis.Analytic.IsolatedZeros`;
- `AnalyticOnNhd.preimage_zero_mem_codiscreteWithin` in `Mathlib.Analysis.Analytic.Order`;
- `isDiscrete_of_codiscreteWithin` and `HereditarilyLindelofSpace.isLindelof.countable_of_isDiscrete`;
- `AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq` for the identity principle.

### 2.1 Nonzero analytic function

Assume `AnalyticOnNhd ℂ g Dρ` and choose z₀∈Dρ with g z₀≠0. The theorem

  hg.preimage_zero_mem_codiscreteWithin hg0 hz₀ hU

gives

  g ⁻¹' {0}ᶜ ∈ Filter.codiscreteWithin Dρ.

The complement of the zero set is therefore codiscrete within Dρ, so the zero set is discrete within Dρ via `isDiscrete_of_codiscreteWithin`.

Because ℂ is second countable, it is hereditarily Lindelöf. Apply

  (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete

to conclude countability.

### 2.2 Why a nonzero point exists

If g is not identically zero on Dρ, choose z₀∈Dρ with g z₀≠0. If the current source provides only `¬ EqOn g 0 Dρ`, classical negation elimination gives such z₀. If it provides `g ≠ 0` as a function, use extensionality to obtain a point and then the domain-membership proof.

## 3. Application to PARTIAL_SCHANUEL

For each finite selected observation family J and nonzero rational polynomial P, let

  g_{J,P}(s) = P((branchObservationFunction j s)_{j∈J}).

Each observation function is analytic on Dρ, so g_{J,P} is analytic there by closure under finite sums/products and constant coefficients.

PS-B1.3 gives algebraic independence of the selected observation germs over ℂ. Thus P(g_j) is not identically zero for every nonzero P∈ℚ[X_j:j∈J]. PS-B2.1 makes its zero set countable.

## 4. Formal status

The zero-set theorem itself is a standard Mathlib composition of pinned declarations. The remaining work is to instantiate it for the exact `branchDomain rho` and selected observation functions, and to compile the theorem on Leaner-01.

PS-B2.1 remains OPEN. No CI request or `!=!` signal has been issued for this bridge.

## Exact signature correction

The pinned theorem has signature `(h₁f : AnalyticOnNhd ℂ g U) (h₂f : g x ≠ 0) (hx : x ∈ U) (hU : IsConnected U)`. The call is `hg.preimage_zero_mem_codiscreteWithin hg0 hz hU` with `hg0 : g z₀ ≠ 0` and `hz₀ : z₀ ∈ Dρ`. It returns `g ⁻¹' {0}ᶜ ∈ codiscreteWithin Dρ`.
