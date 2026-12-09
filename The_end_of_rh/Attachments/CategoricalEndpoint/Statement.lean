import TheEndOfRH.Endpoints.UniversalRH.Statement

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- All marked spectral occurrences, before any zero-line hypothesis. -/
def SpectralObject (U : UniversalCompletedLFamily) :=
  {p : U.Object × ℂ // U.nontrivialZero p.1 p.2}

def RealLocus (U : UniversalCompletedLFamily) :=
  {p : SpectralObject U // p.val.2.re = (1 : ℝ) / 2}

/-- Underlying inclusion of the real-locus counit in the slice over C.
Bijectivity is the set-level isomorphism criterion. -/
def realLocusCounit (U : UniversalCompletedLFamily) :
    RealLocus U → SpectralObject U := Subtype.val

def UNIVERSAL_CATEGORICAL_ENDPOINT (U : UniversalCompletedLFamily) : Prop :=
  Function.Bijective (realLocusCounit U)

end TheEndOfRH
