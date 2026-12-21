#!/usr/bin/perl
# Generate a count-only variant from the pinned Apache-2.0 Export.lean.
# Keep the original visits including letE normalization and grouped records.
use strict;
use warnings;
local $/;
my $s = <STDIN>;
die "Expected 3 output sites" unless (() = $s =~ /IO\.println/g) == 3;
$s =~ s/^structure State where\n/structure State where\n  records : Nat := 0\n  declarations : Nat := 0\n  seenAxioms : Array Name := #[]\n/m or die "State";
$s =~ s/  let s ← rec\n/  let _ ← rec\n/ or die "primitive visitor";
$s =~ s/^  IO\.println \(s\.setObjVal! namespaced idx\)\.compress$/  modify fun st => { st with records := st.records + 1 }/m or die "primitive sink";
$s =~ s/\(namespaced: String\)/(_namespaced: String)/ or die "parameter";
$s =~ s/^  \| \.axiomInfo val => do$/  | .axiomInfo val => do\n    modify fun st => { st with seenAxioms := st.seenAxioms.push val.name }/m or die "axioms";
$s =~ s/^  dumpObj \(fields : List \(String × Json\)\) : M Unit :=\n    IO\.println <\| Json\.mkObj fields \|>\.compress$/  dumpObj (_fields : List (String × Json)) : M Unit :=\n    modify fun st => { st with records := st.records + 1, declarations := st.declarations + 1 }/m or die "declaration sink";
$s =~ s/^  IO\.println exportMetadata\.compress$/  modify fun st => { st with records := st.records + 1 }/m or die "metadata sink";
# Elide unused JSON allocation without eliding the monadic arguments.
$s =~ s/^(mutual\n)/\@\[inline\] def discardObj (_fields : List (String × Json)) : Json := .null\n\n$1/m or die "mutual";
$s =~ s/^(partial def dumpExprAux .*?)^where$/
   my $block = $1; $block =~ s{\.mkObj \[}{discardObj [}g; $block . "where"
/mse or die "expression visitor";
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
