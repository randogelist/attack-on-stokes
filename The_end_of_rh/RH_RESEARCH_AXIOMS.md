# RH research axioms — Dedekind root

Status: ADMITTED_RESEARCH_AXIOM / NATIVE_WORK_PASS at 58ec124ee1602b093f80d912c5a527718b110c71.
See [exact native result](DEDEKIND_RESEARCH_NATIVE_WORK_PASS.md).
Scope: opt-in DedekindRHResearch, one flat RH endpoint directory per family.
User-authorized research assumption. Not unconditional proof, final
certification, database admission, or a claim that the conjecture is solved.

## RE_DEDEKIND_RH

Exact declaration: [DedekindRH/ResearchAxiom.lean](DedekindRH/ResearchAxiom.lean).

```lean
axiom RE_DEDEKIND_RH : ALL_FIELD_DEDEKIND_RH
```

This is the existing literal endpoint for every number field in the fixed
Lean Type universe. It asserts existence of a genuine continuation agreeing
with Mathlib's Dedekind zeta on Re(s)>1 and critical-line location of its
zeros in 0<Re(s)<1. It is not the weaker represented-family predicate.
"Unconditional research axiom" means the declaration has no hypotheses;
it is an additional unproved assumption of this research theory.

## Lower branch

```text
RE_DEDEKIND_RH (admitted)
  -> Galois Dedekind RH
     -> Abelian Dedekind RH
        -> Dirichlet GRH  [RHAX06]
           -> classical RH
           -> character RH
  -> literal Dedekind family zero-line law
     -> finite-order Hecke GRH  [RHAX04]
        -> finite-image Artin RH [RHAX05]
```

[DownwardsFromRoot.lean](DedekindRH/DownwardsFromRoot.lean) supplies the
parameterized receiving theorem, with explicit arithmetic providers.
[ResearchDownwards.lean](DedekindRH/ResearchDownwards.lean) specializes it
to the new axiom and the already admitted selected data RHAX00, RHAX04,
RHAX05 and RHAX06. RHAX03 continuation existence is now derivable from the
Dedekind research root in this branch and need not be separately assumed
by the new lower capstone. The upper-chain RHAX01, RHAX02 and RHAX03 are
not used by the new capstone. This is a source-level dependency assessment,
not a completed transitive kernel audit.

The lower capstone `TheEndOfRH.ResearchAxioms.RE_DEDEKIND_RH_DOWNWARDS_CLOSURE`
has no explicit hypotheses in that extended theory. The separate classical
RH receiver uses RE_DEDEKIND_RH and RHAX06. Full literal realization of the
represented finite Hecke and Artin families is still unverified.

No upward implication to general Hecke, Grand, Universal or motivic RH
is introduced. No Master or AHVRPNT premise is used. The existing
Universal-root conditional native work pass at
d18363bb0ed1db4c636470e0aac3782fc15563fd is unchanged and remains
independent of this research axiom.

Native work-check target (opt-in): +DedekindRHResearch:leanArts.
The original Dedekind research target has a matching native result; the new contraction needs its own check.

## Axiom contraction

See [RH_AXIOM_CONTRACTION.md](RH_AXIOM_CONTRACTION.md) for the active five-declaration inventory and isolated two-declaration literal branch. RHAX01–03 are now legacy-only source modules, not active research imports. The new full-tree receiver remains conditional on Universal RH; the independent lower closure does not.
