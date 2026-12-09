# RH-only downward chain

Active focus: Universal RH -> RH-family endpoints. Only downward arrows.
Master and spectral certificates remain separate external entry points;
they are not assumed or output by the focused theorem.

Theorem: TheEndOfRH.RH_DOWNWARDS_CHAIN
Source: [TheEndOfRH/RHOnly.lean](TheEndOfRH/RHOnly.lean)

```lean
theorem RH_DOWNWARDS_CHAIN (U : UniversalCompletedLFamily)
    (F : RHFamilyData) (C : ExactFamilyCoverage U F)
    (hu : UNIVERSAL_RH U) : RHOnlyResults U F
```

The flat [RH-family tree](RH_FAMILY_TREE.md) contains the actual endpoint source owners. [RHFamilyTree.lean](RHFamilyTree.lean) is the default RH-only entry. Non-RH material is retained under [Attachments/](Attachments/).

```text
Universal RH
  -> Grand RH
    -> General Hecke GRH
      -> represented Dedekind RH
        -> literal all-field Dedekind RH
          -> Galois Dedekind RH
            -> Abelian Dedekind RH
              -> Dirichlet GRH
                -> character-specific RH
                -> classical RH
        -> finite-order Hecke GRH
          -> finite-image Artin RH
  -> represented motivic RH
```

ExactFamilyCoverage retains the given literal all-field continuation,
class-field product, signed Brauer order, cyclotomic factorization and
zero-cover data. They are NOT RH hypotheses, but they have not been
constructed for every intended family. Grand/Hecke/Artin/motivic scope
remains represented-family conditional. The existing reduced native
Artin and direct Dirichlet routes remain in the project as alternatives.

Historical native evidence: the prior CoreMain and CoreMainReduced
modules built at source 4d8f32bf14eb59d9dafa09f3c257932a22e95538,
run 48430079099, worker 01, terminal exit 0. This verifies the prior
conditional assembly on that exact source, not this new RH-only target.

No Master, V40, AHVRPNT or categorical proof is required by the focused
capstone or imported directly by its RH-only statement aggregate.
Imported Langlands donor modules may have shared transitive dependencies;
no claim of transitive axiom audit is made.

The focused module TheEndOfRH.RHOnly compiled as part of the successful
opt-in axiomatic build at d18363bb0ed1db4c636470e0aac3782fc15563fd. Its independent
standalone target +TheEndOfRH.RHOnly:leanArts has not been separately submitted
at that revision. See [exact native work evidence](RH_AXIOMATIC_NATIVE_WORK_PASS.md).
Original Master assemblies and historical evidence records retained.

The opt-in [axiomatic downstream closure](RH_AXIOMS.md) specializes the original theorem to a fixed covered family and uses named provider axioms. The default entry retains its original parameterized theorem.
