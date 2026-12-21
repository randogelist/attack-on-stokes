#!/bin/bash
# Zenodo 25423936. Restore mathematical imports offline and leave them unchanged.
set -euo pipefail
umask 077
ulimit -c 0
driver=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd "$driver/../OZDI_asym"
tmod=OZDI_asym.ZETA_FRONTIER.main
zmod=OZDI_asym.ZETA_FRONTIER_ODD_SPECIALISATION.main
export LEAN_SYSROOT=/opt/lean/toolchains/lean-4.33.0-linux
export LEAN_ABORT_ON_PANIC=1
lake=$LEAN_SYSROOT/bin/lake
lean=$LEAN_SYSROOT/bin/lean
fail() { echo "ZEN_ERC_STOP $*" >&2; exit 1; }
binding=$(perl -MJSON::PP -e '
  my $b = decode_json($ENV{LEANER_NATIVE_LEASE} // "{}");
  my $prefix = substr($ARGV[0],0,10);
  die "Require assigned Zenodo ERC request on Leaner 1\n"
    unless ($b->{slot} // "") eq "01" && ($b->{source} // "") eq $ARGV[0]
      && ($b->{request} // "") =~ /\Aozdi-zen-erc-$prefix-e01-r[0-9]+\z/
      && $b->{run} && $b->{attempt};
  print join(" ", "ZEN_ERC_BINDING", map { "$_=$b->{$_}" } qw(request slot source run attempt));
' "$(git rev-parse --verify HEAD)")
[[ -x $lake && -x $lean && $(<lean-toolchain) == leanprover/lean4:v4.33.0 ]] || fail "toolchain"
prefix=/var/cache/leaner-e-attack-on-stokes/4.33.0--attack-on-stokes--slot-
[[ $LAKE_CACHE_DIR == "$prefix"[0-9][0-9]/lean-only ]] || fail "cache basis"
# Read existing object names, including the meter sources and both import trees.
while read -r oid path; do
    [[ $(git rev-parse --verify "HEAD:$path") == "$oid" ]] || fail "changed input $path"
done <"$driver/zenodo-inputs.tsv"
state="$driver/.lake/zenodo-erc"
mkdir -p "$state"
unset LAKE_ARTIFACT_CACHE LEAN_PATH LEAN_SRC_PATH
export LAKE_RESTORE_ARTIFACTS=true
restored() {
    local receipt="$state/$1.restored" obj
    obj=$(printf '%s' "$2" | tr . /)
    [[ -s $receipt && -s .lake/build/lib/lean/$obj.olean ]] && grep -Fxq -- "$binding" "$receipt"
}
probe() {
    local key=$1 mod=$2 rc
    if restored "$key" "$mod"; then return 0; fi
    echo "ZEN_ERC_PROBE $key $mod cache=$LAKE_CACHE_DIR no_build=true"
    if "$lake" --no-cache --offline --no-build build "+$mod:leanArts" >"$state/$key.log" 2>&1; then
        printf '%s\ncache=%s\n' "$binding" "$LAKE_CACHE_DIR" >"$state/$key.restored"
        restored "$key" "$mod" || fail "missing object $mod"
        echo "ZEN_ERC_RESTORED $key $mod"
    else
        rc=$?
        if (( rc != 3 )); then tail -n 25 "$state/$key.log" >&2; fail "cache probe $rc"; fi
        echo "ZEN_ERC_CACHE_MISS $key"
    fi
}
if [[ $# == 1 && $1 == --probe ]]; then
    probe T05 "$tmod"
    probe Z02 "$zmod"
    exit 0
fi
[[ $# == 0 && $LAKE_CACHE_DIR == "$prefix"01/lean-only ]] || fail "wrong action or slot"
restored T05 "$tmod" || fail "T05 cache miss"
restored Z02 "$zmod" || fail "Z02 cache miss"
manifest="$driver/zenodo-roots.tsv"
roots=()
while IFS=$'\t' read -r label root; do
    [[ $label =~ ^[A-Z][0-9][0-9]$ && $root =~ ^[A-Za-z_][A-Za-z_0-9.]*$ ]] || fail "invalid selector"
    roots+=("$root")
done <"$manifest"
[[ ${#roots[@]} == 52 ]] || fail "root manifest size"
out=$(mktemp -d "$HOME/OZDI_ZEN_ERC.XXXXXXXX")
trap 'echo "ZEN_ERC_STOP line=$LINENO diagnostics=$out" >&2' ERR
printf '%s\nmodules=%s,%s roots=%s format=3.1.0 mode=count-only\n' "$binding" "$tmod" "$zmod" "${#roots[@]}" | tee "$out/inputs.txt"
paths=$("$lake" --no-cache --offline env /usr/bin/printenv LEAN_PATH)
[[ -n $paths ]] || fail "empty LEAN_PATH"
mathdir=$PWD
# Compare the counter's axiom sets with Lean's own readback for each root.
{
  printf 'import %s\nimport %s\n' "$tmod" "$zmod"
  for root in "${roots[@]}"; do printf '#print axioms %s\n' "$root"; done
} | LEAN_PATH="$paths" "$lean" --tstack=400000 --stdin | tee "$out/axioms.txt"

# Build only the pinned measurement tools if absent. Compare the generated
# source with the existing Leaner 1 meter before reusing its private package.
meter=$(cd "$driver/../qqrh-erc" && pwd -P)
cd "$meter"
view=$(mktemp -d "$state/tool.XXXXXXXX")
tools_start=$(date +%s%3N)
tool="$view/tool"
mkdir "$tool"
cp lean4export/{Export.lean,Main.lean,lakefile.toml,lake-manifest.json,lean-toolchain,LICENSE} "$tool/"
cp Compare.lean "$tool/"
flags=()
perl record-sink.pl "${flags[@]}" <lean4export/Export.lean >"$tool/CountExport.lean"
cat >> "$tool/lakefile.toml" <<'TOML'

[[lean_lib]]
name = "CountExport"

[[lean_exe]]
name = "qqrhCount"
root = "Compare"
supportInterpreter = true
TOML
# A private tool package survives the CI checkout. Lake still checks the
# native outputs before each use. Never retain the math imports in it.
{
  cache_home=$HOME/.qqrh-meter-4.33.0
  mkdir -p -m 700 -- "$cache_home"
  [[ -d $cache_home && ! -L $cache_home && -O $cache_home &&
     $(stat -c %a "$cache_home") == 700 ]] || fail "unsafe private meter path"
  # Read existing source object IDs. Compare the full generated inputs too.
  tool_ids=$(git -C "$meter" rev-parse HEAD:qqrh-erc/lean4export HEAD:qqrh-erc/record-sink.pl HEAD:qqrh-erc/Compare.lean HEAD:qqrh-erc/compare.sh)
  mapfile -t parts <<<"$tool_ids"
  [[ ${#parts[@]} == 4 ]] || fail "missing meter input"
  for k in "${parts[@]}"; do [[ $k =~ ^[0-9a-f]{40}$ ]] || fail "invalid meter input"; done
  key=$(IFS=-; echo "${parts[*]}")
  keep="$cache_home/$key-${#flags[@]}"
  if [[ ! -e $keep && ! -L $keep ]]; then
    stage=$(mktemp -d "$cache_home/.new.XXXXXXXX")
    cp -- "$tool"/* "$stage/"
    mv -Tn -- "$stage" "$keep"
    [[ ! -e $stage ]] || fail "overlapping meter creation"
    echo "QQRH_TOOL_PACKAGE new"
  else
    echo "QQRH_TOOL_PACKAGE existing"
  fi
  [[ -d $keep && ! -L $keep && -O $keep && $(stat -c %a "$keep") == 700 ]] ||
    fail "unsafe private meter package"
  for f in "$tool"/*; do
    dest="$keep/${f##*/}"
    [[ -f $dest && ! -L $dest && -O $dest ]] && cmp -s -- "$f" "$dest" ||
      fail "meter input differs: ${f##*/}"
  done
  [[ ! -L $keep/.lake && ( ! -e $keep/.lake || -O $keep/.lake ) ]] ||
    fail "unsafe meter output path"
  tool=$keep
}
cd "$tool"
if "$lake" --no-cache --offline --no-build build lean4export qqrhCount >"$out/tool-restore.log" 2>&1; then
  echo 'QQRH_METER_RESTORED lean4export qqrhCount'
else
  result=$?
  if (( result != 3 )); then
    tail -n 30 "$out/tool-restore.log" >&2
    fail "counter restore failed with exit $result"
  fi
  echo 'QQRH_METER_MISS preparing only the two standalone tools offline'
  if ! "$lake" --no-cache --offline build lean4export qqrhCount >"$out/tool.log" 2>&1; then
    tail -n 40 "$out/tool.log" >&2
    fail "counter build failed"
  fi
fi
counter="$tool/.lake/build/bin/qqrhCount"
reference="$tool/.lake/build/bin/lean4export"
[[ -x $counter && -x $reference ]] || fail "missing counter or exporter"
# Two real single-theorem streams and a repeated selector after a different root.
"$counter" Init -- funext Nat.add_comm funext >"$out/control.log"
for thm in funext Nat.add_comm; do
  n=$("$reference" Init -- "$thm" | wc -l)
  [[ $n -gt 1 ]] || fail "empty fixture $thm"
  expected=1
  if [[ $thm == funext ]]; then expected=2; fi
  [[ $(grep -Fc "QQRH_COUNT theorem=$thm records=$n " "$out/control.log") == "$expected" ]] ||
    { cat "$out/control.log"; fail "fixture $thm expected $n"; }
  echo "QQRH_CONTROL theorem=$thm exporter=$n counter=$n repetitions=$expected"
done

echo "ZEN_ERC_TOOLS elapsed_ms=$(( $(date +%s%3N) - tools_start ))"
cd "$mathdir"
echo "ZEN_ERC_START roots=${#roots[@]}"
LEAN_PATH="$paths" "$counter" "$tmod" "$zmod" -- "${roots[@]}" 2>&1 | tee "$out/count.log"
perl -e '
  use strict;
  use warnings;
  my ($manifest, $readback, $log) = @ARGV;
  open my $m, "<", $manifest or die $!;
  open my $a, "<", $readback or die $!;
  open my $l, "<", $log or die $!;
  my $axioms = do { local $/; <$a> };
  $axioms =~ s/\s+/ /g;
  sub canonical {
    my $xs = shift;
    $xs =~ s/\s+//g;
    my @xs = split /,/, $xs;
    for my $x (@xs) {
      die "Unexpected axiom $x\n" unless $x =~ /\A(?:propext|Quot\.sound|Classical\.choice)\z/;
    }
    return join(",", sort @xs);
  }
  my @rows = grep { /^QQRH_COUNT / } <$l>;
  my (%seen, %labels);
  while (my $line = <$m>) {
    chomp $line;
    my ($id,$root) = split /\t/, $line;
    die "Duplicate selector $line\n" if $seen{$root}++ || $labels{$id}++;
    my $row = shift @rows // die "Missing result $line\n";
    my ($n,$names,$levels,$exprs,$decls,$ms,$ax) = $row =~
      /^QQRH_COUNT theorem=\Q$root\E records=(\d+) names=(\d+) levels=(\d+) exprs=(\d+) declaration_records=(\d+) traversal_ms=(\d+) axioms=#\[(.*)\]$/;
    die "Record mismatch $line\n" unless defined($ax) && $exprs && $decls &&
       $n == 1+$names+$levels+$exprs+$decls;
    my ($read) = $axioms =~ /\x27\Q$root\E\x27 depends on axioms: \[([^\]]*)\]/;
    $read = "" if $axioms =~ /\x27\Q$root\E\x27 does not depend on any axioms/;
    die "Axiom mismatch $line\n" unless defined($read) && canonical($ax) eq canonical($read);
    die "T05 regression\n" if $id eq "T05" && $n != 7361029;
    print "ZEN_ERC_RESULT $id records=$n elapsed_ms=$ms\n";
  }
  die "Extra result\n" if @rows;
  print "ZEN_ERC_COMPLETE roots=",scalar(keys %seen),"\n";
' "$manifest" "$out/axioms.txt" "$out/count.log" | tee "$out/result.txt"
