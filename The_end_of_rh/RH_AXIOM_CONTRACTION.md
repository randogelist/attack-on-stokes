# Active RH axiom contraction

The admitted literal Dedekind research root is retained. The complete lower
branch has a matching native work pass at 58ec124ee1602b093f80d912c5a527718b110c71.
See [exact evidence](DEDEKIND_RESEARCH_NATIVE_WORK_PASS.md).

## Active project-level inventory (source inspection)

| Declaration | Status in Dedekind-rooted research theory |
|---|---|
| RE_DEDEKIND_RH | Retained research axiom |
| RHAX00_FAMILY_DATA | Retained for the fixed represented families |
| RHAX01_GRAND_HECKE_COVER | Retired from active roots; legacy edge only |
| RHAX02_HECKE_DEDEKIND_COVER | Retired from active roots; legacy edge only |
| RHAX03_DEDEKIND_CONTINUATION | Retired from active roots; derived as RE_DEDEKIND_CONTINUATIONS |
| RHAX04_CLASS_FIELD_PRODUCT | Retained for Dedekind-to-finite-Hecke |
| RHAX05_BRAUER_ORDERS | Retained for finite-Hecke-to-Artin |
| RHAX06_CYCLOTOMIC_FACTORIZATION | Retained for abelian-Dedekind-to-Dirichlet |

Three old declarations are excluded from the active research import
closure. Their exact files and module names remain in
[legacy attachments](Attachments/LegacyUniversalAxioms/), solely for the
original independent Universal-root route. The previous native evidence
is not transferred to the changed revision.

RHAX03 is genuinely supplied by the existence component of the admitted
literal Dedekind endpoint. RHAX01 and RHAX02 are bypassed, not established
as propositions. The class-field product, signed Brauer orders and
cyclotomic factorization are arithmetic realizations, not consequences
of a zero-line law alone. No new axiom is added here.

## Three receiving targets

| Target | Project-level declared inputs used by the source | Root RH premise |
|---|---|---|
| DedekindRH.ResearchLiteral | RE_DEDEKIND_RH, RHAX06 | None |
| DedekindRHResearch | RE_DEDEKIND_RH, RHAX00, RHAX04, RHAX05, RHAX06 | None |
| RHFamilyTreeContracted | Same five as DedekindRHResearch | Universal RH on selectedUniversal |

The literal branch isolates the literal number-field and Dirichlet
descendants from the arbitrary represented Hecke and Artin family
selection. DirichletGRH.Axioms now imports only its arithmetic interface;
the RHAX06 declaration is unchanged. The Galois and abelian restrictions
and analytic-continuation existence themselves need only RE_DEDEKIND_RH.

The full contracted tree keeps the original thirteen output fields.
Grand, general Hecke and motivic RH are obtained directly from the
already constructed coverage of the fixed selectedUniversal. The
Dedekind branch is supplied by its independent admitted root and the
existing downstream theorem. This does not derive any upper-family RH
from Dedekind, prove RHAX01 or RHAX02, or assert full arithmetic realization
of the represented families. The strict edge-based chain remains
available as RHFamilyTreeAxiomatic. The default parameterized RHFamilyTree
remains unchanged and does not import these research axioms.

[Contracted capstone](TheEndOfRH/RHOnlyContracted.lean)
· [Literal branch](DedekindRH/ResearchLiteral.lean)
· [Opt-in root](RHFamilyTreeContracted.lean).

Source status of new contraction: PREPARED_UNCOMPILED.
Native target: +RHFamilyTreeContracted:leanArts.
This is a source-level axiom dependency register, not a transitive
kernel audit or final certification.
