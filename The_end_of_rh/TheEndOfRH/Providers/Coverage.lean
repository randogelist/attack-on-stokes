import TheEndOfRH.Providers.Arithmetic

set_option autoImplicit false
noncomputable section

namespace TheEndOfRH

open LanglandsAssembly

/-- Families are fixed independently of the Master hypothesis.
The grand, general/finite Hecke, Artin and motivic carriers must be matched
to genuine complete families before their selected endpoints are called literal. -/
structure RHFamilyData where
  grand : LanglandsFamily
  hecke : StripLFamily
  dedekind : DedekindFamily
  finiteHecke : StripLFamily
  artin : ArtinOrderFamily
  motivic : StripLFamily

/-- Only downward coverage and classical factorization readouts.
No field supplies Master, Universal RH, RH, GRH or any target inhabitant.
There is no reverse/upward bridge. -/
structure ExactFamilyCoverage (U : UniversalCompletedLFamily) (F : RHFamilyData) where
  grand : GrandSubfamilyEmbedding F.grand U
  hecke : ZeroCover F.hecke.marked (grandMarked F.grand)
  dedekind : ZeroCover (dedekindMarked F.dedekind) F.hecke.marked
  allFields : DedekindAllFieldCoverage F.dedekind
  classField : FiniteHeckeDedekindProduct F.dedekind F.finiteHecke
  brauer : BrauerOrderSupply F.finiteHecke F.artin
  cyclotomic : CyclotomicFactorizationSupply
  motivic : ZeroCover F.motivic.marked U

end TheEndOfRH
