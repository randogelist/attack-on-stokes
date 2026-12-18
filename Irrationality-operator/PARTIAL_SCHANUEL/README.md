# PARTIAL_SCHANUEL

> **Scope correction (2026-12-18):** The active requested endpoint is now
> [FDSP2_CLASSICAL_SCHANUEL_MATCH](../FDSP2_CLASSICAL_SCHANUEL_MATCH/README.md).
> That minimal spine proves the classical lower bound n for FDSP2-generated
> tuples without Ax. This directory is retained as the earlier, stronger
> Ax/excess-one research route. Its n+1 and aleph-zero goals are not required
> for the current classical-match target and must not be pulled into its
> dependency chain.

Branch: main  
Repository: randogelist/attack-on-stokes  
Package: Irrationality-operator  
Parent analytic source: FDSP2_HYPERTRANSCENDENCE  
Classification: A-Tierable-potential  
Evidence status: mathematical bridge prepared; no Lean implementation, native work pass, or final certification claimed.

## Frozen objective

Construct a countable FDSP₂-generated family of complex numbers satisfying a Schanuel-type lower bound for every finite subfamily.

Fix:
- an integer b >= 2;
- a real parameter sigma and one admissible FrontdoorCode b sigma;
- a positive dilation lambda;
- a positive real branch parameter rho;
- the logarithmic branch shifts

  h_k = rho (log rho + 2 pi i k),  k in N.

Let

  f_k(s) = F_{A_c}(s + h_k, lambda)

on the common right half-plane

  D_rho = {s in C : Re(s) > 1 - rho log rho}.

The numerical observations are

  z_k = f_k(s_0).

The proposed endpoint asserts that there is a countable exceptional set E in D_rho such that, for every s_0 outside E:

1. (z_k) is linearly independent over Q;
2. for every nonempty finite I subset N,

   trdeg_Q Q(z_k, exp(z_k) : k in I) >= |I| + 1.

In particular, the classical Schanuel lower bound >= |I| holds for this structured FDSP₂ family. The stronger +1 bound is the one supplied by the one-derivation Ax inequality before specialization.

For the infinite family:

  trdeg_Q Q(z_k, exp(z_k) : k in N) = aleph_0.

This is a restricted, FDSP₂-generated Schanuel theorem. It is not the universal Schanuel conjecture for arbitrary Q-linearly independent complex tuples.

## Native source anchors

The exact FDSP₂ source anchor is:

- FDSP2_HYPERTRANSCENDENCE/README.md
- FDSP2_HYPERTRANSCENDENCE/main.lean
- FDSP2_HYPERTRANSCENDENCE/Spine/Family.lean
- FDSP2_HYPERTRANSCENDENCE/Spine/Realization.lean
- FDSP2_HYPERTRANSCENDENCE/Spine/Field.lean
- FDSP2_HYPERTRANSCENDENCE/Spine/Labels.lean

The key declaration is FDSP2_HYPERTRANSCENDENCE_GERMS. It states algebraic independence over C of the full indexed jet family together with the argument coordinate and ordinary shifted L-derivative rows. The selected functions f_k are the subfamily with derivative orders m = ell = 0, fixed lambda, and pairwise distinct shifts h_k.

The current repository source identifies FDSP2 as an unsubmitted Lean source candidate. Its mathematical theorem is used here as the parent theorem, but the repository evidence is not upgraded by this downstream package.

## Base identities

See BASE_IDENTITIES.md.

## Proof spine

See PROOF_SPINE.md.

## Formalization plan

See FORMALIZATION_PLAN.md. The project Lake configuration is deliberately unchanged at this stage: the Ax differential theorem and the meromorphic-function specialization layer must be represented by real theorem providers, not placeholder axioms.

## Scope boundary

This package does not:
- prove classical Schanuel for arbitrary complex tuples;
- assert algebraic independence of every pair (z_k, exp(z_k));
- infer numerical independence from functional independence without the Ax and specialization steps;
- use KING or FDSP₁ as premises;
- promote the FDSP₂ source candidate to native-verified or certified status.

The branch shifts h_k are the inputs to FDSP₂. The Schanuel inputs are z_k = f_k(s_0), not h_k themselves.

## Canonical dependency chain

The ordered derivation is now frozen in [DEPENDENCY_CHAIN.md](DEPENDENCY_CHAIN.md). It records PS-01 through PS-09, including the common analytic domain, Q-linear independence modulo constants, Ax's one-derivation inequality, finite independent-subfamily selection, simultaneous numerical specialization, and the countable endpoint.


## Prelean source spine

The initial uncompiled Lean source layer is now present:

- `Core_uncompiled.lean` — exact logarithmic branch shifts, zero-order FDSP₂ jet labels, and extraction of the branch family from `family_independent`.
- `AxBridge_uncompiled.lean` — explicit finite Ax-observation provider; its discharge must use the meromorphic differential field and the published Ax theorem.
- `Specialization_uncompiled.lean` — explicit common exceptional-set and numerical specialization provider.
- `Main_uncompiled.lean` — conditional assembly of the finite numerical conclusion and simultaneous rational linear independence.

The opt-in Lake library `PartialSchanuel` is registered in `lakefile.toml`; it is not a default target. No existing target was changed.

The formal target is restricted to nonempty finite branch sets, since the `|I|+1` bound is not meaningful for the empty set. The specialization domain is explicitly `{s : ℂ | 1 < s.re + rho * Real.log rho}`.

All source files are uncompiled. The Ax and specialization providers remain explicit proof obligations; no global axiom, `sorry`, or `admit` is introduced.

The capstone also includes `PARTIAL_SCHANUEL_unbounded_finite_rank`: from the finite bound it derives algebraically independent observation subfamilies of arbitrarily large finite size. Together with countability of the observation family, this is the intended `aleph_0` transcendence-degree conclusion; the current Lean source avoids depending on a particular transcendence-degree API.


## Prelean audit

[PRELEAN_AUDIT.md](PRELEAN_AUDIT.md) records the source-only review, the exact remaining Ax and specialization obligations, and the distinction between unbounded finite rank and a formally assembled aleph-zero transcendence-degree equality. No Lean execution or native verification is claimed.


## Differential-field prelean design

[AX_DIFFERENTIAL_FIELD_DESIGN.md](AX_DIFFERENTIAL_FIELD_DESIGN.md) specifies a candidate field of analytic germs at positive real-part infinity, its quotient-rule derivation, the constant-field obligation, and the embedding of FDSP₂ germs. The exact Ax rank term remains to be authenticated; the proposed `|I|+1` bound uses only rank one and must not be strengthened to `2|I|` without further proof.


## Frozen closure protocol

The complete six-bridge closure checklist and work protocol are frozen in [BRIDGE_REGISTER.md](BRIDGE_REGISTER.md). The six bridges are PS-B1.1 through PS-B3. Each is closed only after its mathematical derivation, actual Lean proof, all subbridges, and exact native E-worker exit-zero diagnostics are established. Emit `!=!` once per individually closed bridge, with its evidence. A conditional provider-interface build does not close a bridge.

## Current native evidence correction

The four conditional source modules (`Core_uncompiled`, `AxBridge_uncompiled`, `Specialization_uncompiled`, `Main_uncompiled`) were successfully built on `leaner-e-01` in run #1657, request `partial-schanuel-ax01-ba8caec-e01-r6`, with exit code zero. The earlier statements in this README describing those modules as uncompiled are superseded. Their provider assumptions remain unproved; none of the six bridges is closed.
