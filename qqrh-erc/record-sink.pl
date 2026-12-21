#!/usr/bin/perl
# Generate a count-only variant from the pinned Apache-2.0 Export.lean.
# Keep the original visits including letE normalization and grouped records.
use strict;
use warnings;
local $/;
my $s = <STDIN>;
die "Expected 3 output sites" unless (() = $s =~ /IO\.println/g) == 3;
$s =~ s/^structure State where\n/structure State where\n  records : Nat := 0\n  declarations : Nat := 0\n  seenAxioms : Array Name := #[]\n/m or die "State";
# No primitive indices are serialized. Mark a key on entry, preserving all
# recursive visits. Take the table out of State before modifying it.
my $visit = <<'LEAN';
  let tbl ← modifyGet fun st => (getM st, setM st {})
  let (seen, tbl') := tbl.containsThenInsertIfNew x 0
  modify fun st => setM st tbl'
  unless seen do
    let _ ← rec
    modify fun st => { st with records := st.records + 1 }
  return 0

@[inline] def discardObj (_fields : List (String × Json)) : Json := .null

def requiresCleanup : Expr → Bool
  | .mdata .. | .letE _ _ _ _ true | .fvar .. | .mvar .. => true
  | _ => false
LEAN
$s =~ s/^  let m ← getM <\$> get\n.*?^  return idx\n/$visit/ms or die "primitive table";
$s =~ s/^  visitedExprs : HashMap Expr Nat := HashMap\.emptyWithCapacity 10000000$/  visitedExprs : HashMap Expr Nat := {}/m or die "initial capacity";
$s =~ s/\(namespaced: String\)/(_namespaced: String)/ or die "parameter";
$s =~ s/^  \| \.axiomInfo val => do$/  | .axiomInfo val => do\n    modify fun st => { st with seenAxioms := st.seenAxioms.push val.name }/m or die "axioms";
$s =~ s/^  dumpObj \(fields : List \(String × Json\)\) : M Unit :=\n    IO\.println <\| Json\.mkObj fields \|>\.compress$/  dumpObj (_fields : List (String × Json)) : M Unit :=\n    modify fun st => { st with records := st.records + 1, declarations := st.declarations + 1 }/m or die "declaration sink";
$s =~ s/^  IO\.println exportMetadata\.compress$/  modify fun st => { st with records := st.records + 1 }/m or die "metadata sink";
# Elide unused JSON allocation without eliding the monadic arguments.
$s =~ s/^(def dumpName .*?)^def dumpUparams /
   my $block = $1; $block =~ s{\.mkObj \[}{discardObj [}g; $block . "def dumpUparams "
/mse or die "name and level visitors";
$s =~ s/^(partial def dumpExprAux .*?)^where$/
   my $block = $1; $block =~ s{\.mkObj \[}{discardObj [}g; $block . "where"
/mse or die "expression visitor";
$s =~ s/^      removeMData e$/      if (e.find? requiresCleanup).isNone then return e\n      removeMData e/m or die "metadata fast path";
$s =~ s/^(partial def dumpConstant \(c : Name\) : M Unit := do\n)/$1  if (← get).visitedConstants.contains c then return\n/m or die "constant guard";
$s =~ s/ \|\| \(← get\)\.visitedConstants\.contains c then$/ then/m or die "constant guard duplicate";
# Nearly all records are Expr keys. Destructure the State before insertion
# to keep a unique table, and combine entry + counting in one state update.
# No other code relies on serialized indices. Keep all original visits and
# the global count's increase by one per key, including under --profile.
my ($state) = $s =~ /structure State where\n(.*?)^abbrev M :=/ms or die "missing state";
my @fields = $state =~ /^  (\w+) : /gm;
die "unsupported exporter state" unless join(' ', @fields) eq
    'records declarations seenAxioms visitedNames visitedLevels visitedExprs visitedConstants noMDataExprs exportMData exportUnsafe ignoreMissing recursorMap';

my $hot = <<'LEAN';
@[inline] def countExprKey (x : Expr) (visit : M Json) : M Nat := do
  let seen ← modifyGet fun (st : State) =>
    let ⟨nr, nd, axs, ns, ls, es, cs, clean, md, un, missing, recs⟩ := st
    let (found, es') := es.containsThenInsertIfNew x 0
    let nr' := if found then nr else nr + 1
    (found, State.mk nr' nd axs ns ls es' cs clean md un missing recs)
  unless seen do
    let _ ← visit
    pure ()
  return 0
LEAN
$s =~ s/^mutual\n/$hot\nmutual\n/m or die "mutual";
$s =~ s/^  getIdx e "ie" \(·\.visitedExprs\) \(\{ · with visitedExprs := · \}\) do$/  countExprKey e do/m
  or die "expression entry";
die "Unhandled output" if $s =~ /IO\.println/;
if (@ARGV && $ARGV[0] eq '--profile') {
  # Measure the records added while emitting each theorem *after* dumpDeps.
  # Keep just a Nat across dumpObj. Retaining a State would copy the tables.
  $s =~ s/^(  \| \.thmInfo val => do\n    dumpDeps val.type\n    dumpDeps val.value\n)/$1    let priorRecords := (← get).records\n/m
    or die "theorem start";
  $s =~ s/^  \| \.quotInfo _ =>/    let added := (← get).records - priorRecords\n    if added ≥ 1000 then\n      IO.eprintln s!"QQRH_COST {added} {c}"\n  | .quotInfo _ =>/m
    or die "theorem end";
}
print "-- Modified for QQRH record counting only. See lean4export\/LICENSE.\n", $s;
