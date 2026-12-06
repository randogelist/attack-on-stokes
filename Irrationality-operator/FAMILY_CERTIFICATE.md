# HVR_LACUNARY_FAMILY_IRRATIONALITY

## Status

The complete local spine passed native Lean work checks: eight independent
edges and seven bridges. The final family bridge B07 proves the theorem and
convergence below with only the stated parameter and growth hypotheses.
No external analytic provider is assumed in the B07 endpoints.

| Component | State |
| --- | --- |
| E01-E08 | Native work pass; exact receipts recorded |
| B01-B07 | Native work pass; each bridge signal emitted after its result |
| Final B07 source | `90544e9d27c95ad6648e8546d6faf2c19d0193e7` |
| Native final build | [Run 47659711987](https://github.com/randogelist/test/actions/runs/47659711987/job/146114263576) |

The edge loop preceded the bridge loop. Each bridge's two input modules
existed before construction; successful producers were confirmed before its
native submission. Independent native work used workers 05 and 09.
The B04/B05 build phases overlapped. Exact source, request and result bindings
are in ADMISSION_EVIDENCE.json; the graph is in ADMISSION_SPINE.json.

## Exact family theorem

Let b,d,c,e be natural numbers with b >= 2, d >= 3 and e > 0. Let
w : Nat -> Nat satisfy

    log(1 + w_j) / d^j -> 0.

For the nonnegative rational shift z = c/e, define

    H = sum_(j>=0) w_j / (b^(d^j) + c/e).

The family result asserts convergence and

    Irrational(H) iff for every n there is j >= n with w_j > 0.

The right side is cofinal positive support, equivalently infinitely many
nonzero weights. Finite support therefore gives a rational value.

The exact final Lean endpoint, in namespace
`IrrationalityOperator.Intermediate`, is:

```lean
theorem B07_lacunary_irrational_iff_cofinal_support
    (b d c e : ℕ) (w : ℕ → ℕ)
    (hb : 2 ≤ b) (hd : 3 ≤ d) (he : 0 < e)
    (hgrowth : Tendsto
      (fun j : ℕ => Real.log (1 + (w j : ℝ)) / (d : ℝ)^j)
      atTop (𝓝 0)) :
    Irrational (∑' j : ℕ,
      (w j : ℝ) / ((b : ℝ)^(d^j) + (c : ℝ) / (e : ℝ))) ↔
        ∀ n : ℕ, ∃ j : ℕ, n ≤ j ∧ 0 < w j
```

The companion `B07_lacunary_rational_shift_summable` proves `Summable` for
the same summand under exactly the same hypotheses. The scaled endpoint
`B07_lacunary_scaled_irrational_iff_cofinal_support` uses integer numerator
A_j = e*w_j and denominator B_j = e*b^(d^j)+c. A termwise equality identifies
that series with H, and e > 0 identifies the two support predicates.
All three endpoints are in `Intermediate/Bridge07.lean`; its native target
is `+Intermediate.Bridge07:leanArts`.

## Complete dependency spine

Each bridge imports its two prerequisite modules. `Core` and `LacunaryCore`
contain shared definitions and interfaces; no edge imports another edge.

| Bridge | Inputs | Result and explicit scope |
| --- | --- | --- |
| B01 | E01 integer-form soundness + E02 denominator clearing | Positive denominators and a positive arbitrarily small scaled tail imply irrationality; an exact prefix implies non-irrationality |
| B02 | E03 actual-series support + E04 quantitative envelopes | Summability, positive denominators and explicit envelopes turn cofinal support into a scaled-tail certificate; noncofinal support gives an exact prefix |
| B03 | B01 + B02 | Abstract series irrationality iff cofinal support, retaining its summability and envelope hypotheses |
| B04 | E05 denominator envelope + E06 vanishing envelope product | Full concrete envelope interface, with the actual-tail estimate still an explicit premise |
| B05 | E07 growth-to-summability/term bound + E08 tail comparison | Actual summability and actual-tail estimate from the stated parameter and growth hypotheses |
| B06 | B04 + B05 | Summability and every concrete envelope field, with no external analytic-provider premise |
| B07 | B03 + B06 | The exact family theorem and original-series convergence above |

The original four analytic obligations are accounted for as follows:

| Obligation | Construction |
| --- | --- |
| AX01: summability | E07, carried through B05/B06 |
| AX02: Q_n <= U_n | E05, carried through B04/B06 |
| AX03: H - S_n <= V_n eventually | E07 supplies the term bound; E08 supplies the tail comparison; B05/B06 combine them |
| AX04: U_n*V_n < epsilon eventually for every epsilon > 0 | E06, carried through B04/B06 |

Thus `EnvelopeInputs` remains an explicit premise at the reusable abstract
bridge B03, but B06 constructs it for this family before B07 uses B03.
Neither an irrationality hypothesis nor `LacunaryAnalyticProvider` occurs
in the final B07 statement. The older `FamilyCertificate.lean` remains the
earlier conditional interface; the intermediate chain does not import it.

## Quantitative certificate

The formal indexing uses n initial summands:

    S_n = sum_(j<n) A_j/B_j,
    Q_n = product_(j<n) B_j,
    Q_n*S_n = P_n, with P_n,Q_n natural and Q_n > 0,
    U_n = (e+c)^n exp(((d^n-1)/(d-1))*log b),
    V_n = 2 exp(-(3/4)*d^n*log b).

The growth hypothesis gives the eventual term bound
exp(-(3/4)*d^j*log b). Its geometric comparison proves convergence and
the eventual tail bound V_n. The denominator estimate gives Q_n <= U_n.
Since d >= 3, the exponential margin 3/4 - 1/(d-1) is at least 1/4;
the remaining linear cost n*log(e+c) is negligible compared with d^n.
Consequently U_n*V_n tends to zero.

Cofinal positive support makes H-S_n strictly positive. The resulting
positive integer forms Q_n*H-P_n can be arbitrarily small, which excludes
rational H. When support is not cofinal, it is eventually zero and H equals
an exact rational prefix.

## Native evidence and scope

`ADMISSION_EVIDENCE.json` records exact source, module target, request ID,
worker, run/attempt, native exit code and phase, with the corresponding
`Built Intermediate...` lines and job URLs. `INTERMEDIATE_ADMISSION.md`
records the edge-first, bridge-second ordering and the two-worker batches.
Use those request-bound observations rather than an overall Actions result
or cache-probe exit alone. Native outputs and caches remain on E:.

The foundation is Lean `leanprover/lean4:v4.33.0` and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`. Assigned workers are
`leaner-e-05` and `leaner-e-09`, through private `randogelist/test/main`.
B07 completed successfully at source 90544e9d27c95ad6648e8546d6faf2c19d0193e7.
Native run 47659711987, attempt 1, job 146114263576, worker
Leaner-05: Built Intermediate.Bridge07, finished/build, exit code 0.
Evidence: https://github.com/randogelist/test/actions/runs/47659711987/job/146114263576.
A bridge signal `!=!` records only the matching bridge work-check and its
exact hypothesis scope.

Native work passes do not constitute final theorem certification, a separate
axiom audit, database admission or binary publication. No provider pin or
overarching MMSM/AHVR research target is changed. The displayed family
endpoint does not assert a Dirichlet-zero spectral identification or
transcendence; the HVR/operator interpretation is not part of this Lean
endpoint.
