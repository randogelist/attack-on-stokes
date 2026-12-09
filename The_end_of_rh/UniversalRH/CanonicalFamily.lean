import TheEndOfRH.Core.TaggedFamily
import TheEndOfRH.Providers.Coverage
import TheEndOfRH.Endpoints.DedekindRH.LiteralCoverage
import TheEndOfRH.Endpoints.DirichletGRH.FromUniversal

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Keep each represented family and each literal family as a distinct
sector, without identifying distinct labels or changing zero predicates. -/
inductive DownwardFamilyTag : Type
  | original
  | grand
  | generalHecke
  | representedDedekind
  | literalDedekind
  | finiteHecke
  | dirichlet
  | motivic

def downwardTagFamily (U : UniversalCompletedLFamily)
    (F : RHFamilyData) : DownwardFamilyTag → UniversalCompletedLFamily
  | .original => U
  | .grand => grandMarked F.grand
  | .generalHecke => F.hecke.marked
  | .representedDedekind => dedekindMarked F.dedekind
  | .literalDedekind => dedekindMarked literalDedekindFamily
  | .finiteHecke => F.finiteHecke.marked
  | .dirichlet => literalDirichletFamily
  | .motivic => F.motivic.marked

/-- Choose this covered Universal family BEFORE fixing the Master premise.
No theorem transports Master(U) to Master(canonicalDownwardFamily U F).
In particular, this construction is not a proof of coverage of the old U. -/
def canonicalDownwardFamily (U : UniversalCompletedLFamily)
    (F : RHFamilyData) : UniversalCompletedLFamily :=
  taggedFamily (downwardTagFamily U F)

theorem canonicalOriginalCover (U : UniversalCompletedLFamily)
    (F : RHFamilyData) :
    ZeroCover U (canonicalDownwardFamily U F) :=
  taggedFamily_cover (downwardTagFamily U F) .original

theorem canonicalGrandCover (U : UniversalCompletedLFamily)
    (F : RHFamilyData) :
    ZeroCover (grandMarked F.grand) (canonicalDownwardFamily U F) :=
  taggedFamily_cover (downwardTagFamily U F) .grand

theorem canonicalGeneralHeckeCover (U : UniversalCompletedLFamily)
    (F : RHFamilyData) :
    ZeroCover F.hecke.marked (canonicalDownwardFamily U F) :=
  taggedFamily_cover (downwardTagFamily U F) .generalHecke

theorem canonicalRepresentedDedekindCover (U : UniversalCompletedLFamily)
    (F : RHFamilyData) :
    ZeroCover (dedekindMarked F.dedekind) (canonicalDownwardFamily U F) :=
  taggedFamily_cover (downwardTagFamily U F) .representedDedekind

theorem canonicalLiteralDedekindCover (U : UniversalCompletedLFamily)
    (F : RHFamilyData) :
    ZeroCover (dedekindMarked literalDedekindFamily)
      (canonicalDownwardFamily U F) :=
  taggedFamily_cover (downwardTagFamily U F) .literalDedekind

theorem canonicalFiniteHeckeCover (U : UniversalCompletedLFamily)
    (F : RHFamilyData) :
    ZeroCover F.finiteHecke.marked (canonicalDownwardFamily U F) :=
  taggedFamily_cover (downwardTagFamily U F) .finiteHecke

theorem canonicalDirichletCover (U : UniversalCompletedLFamily)
    (F : RHFamilyData) :
    ZeroCover literalDirichletFamily (canonicalDownwardFamily U F) :=
  taggedFamily_cover (downwardTagFamily U F) .dirichlet

theorem canonicalMotivicCover (U : UniversalCompletedLFamily)
    (F : RHFamilyData) :
    ZeroCover F.motivic.marked (canonicalDownwardFamily U F) :=
  taggedFamily_cover (downwardTagFamily U F) .motivic

end TheEndOfRH
