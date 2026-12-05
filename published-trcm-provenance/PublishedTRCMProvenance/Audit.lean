import Main

set_option autoImplicit false
noncomputable section

namespace PublishedTRCMProvenance

/-
Pinned provenance audit for
liubaiying101/extended-riemann-hypothesis-totally-real-CM
at 3f71ab605565308bf9434b48fa0ca38173072cf0.

This package does not re-prove or transport the theorem into the 4.33
Langlands assembly. It compiles the published 4.37 theorem roots themselves
and exposes their kernel axiom dependencies.
-/

example : TotallyRealDedekindZetaZerosOnLine :=
  totallyReal_dedekindZeta_zerosOnLine

example : CMDedekindZetaZerosOnLine :=
  cm_dedekindZeta_zerosOnLine

example : TotallyRealDedekindZetaZerosOnLine :=
  New.General.totallyReal_dedekindZeta_zerosOnLine

example : CMDedekindZetaZerosOnLine :=
  New.General.cm_dedekindZeta_zerosOnLine

#print axioms New.General.totallyReal_dedekindZeta_zerosOnLine
#print axioms New.General.cm_dedekindZeta_zerosOnLine
#print axioms totallyReal_dedekindZeta_zerosOnLine
#print axioms cm_dedekindZeta_zerosOnLine

end PublishedTRCMProvenance
