#!/bin/bash
# Called only by the Lean 4.33 Lake targets, in a private native checkout.
# Inputs are mathematical proposals. Lean checks the inequalities on them.
set -euo pipefail
export LC_ALL=C
die() { printf '%s\n' "$*" >&2; exit 1; }
[[ -f tools/Prices.cpp && -f lakefile.lean ]] || die 'Wrong proof package'
mode=$1
key=$2
case "$key" in
  CollatzFoundation|CollatzPairs|CollatzSources|CollatzVisits|CollatzInterval) ;;
  *) die "Unrecognized proof source $key" ;;
esac
root=$PWD/.lake/sources
src=$root/$key
tools=$PWD/tools
space() {
  local free
  free=$(df -B1 --output=avail "$PWD" | tail -1)
  (( free > $1 + 4*1024*1024*1024 )) || die "Insufficient space for $key and workspace reserve"
}
exact() {
  [[ -f $1 && ! -L $1 && $(stat -c %s -- "$1") == "$2" ]] || die "Missing or incomplete $1"
}
if [[ $mode == stage ]]; then
  repo=$3
  rev=$4
  [[ $rev =~ ^[0-9a-f]{40}$ && -d $repo/.git ]] || die "Expected a locked checkout of $key"
  [[ $(git -C "$repo" rev-parse --verify HEAD) == "$rev" ]] || die "Revision mismatch for $key"
  changes=$(git -C "$repo" status --porcelain --untracked-files=no) || die "Cannot inspect $key"
  [[ -z $changes ]] || die "Modified tracked files in $key"
  [[ ! -e $src && ! -L $src ]] || die "Source directory already exists: $src"
  mkdir -p "$root"
  work=$(mktemp -d "$root/.source.XXXXXXXX")
  trap 'rm -rf -- "$work"' EXIT
  # Use only the Git file list. Never edit the original source or share its .lake directory.
  git -C "$repo" ls-files -z -- '*.lean' witness/power.c witness/survival.cpp \
    ':(exclude)lakefile.lean' ':(exclude)IntervalChallenge.lean' >"$work/.files"
  [[ -s $work/.files ]] || die "No inputs for $key"
  while IFS= read -r -d '' name; do
    [[ -f $repo/$name && ! -L $repo/$name ]] || die "Unexpected input file $name"
  done <"$work/.files"
  # Stage in batches. All adapted files are written to fresh files and renamed.
  (
    cd "$repo"
    if [[ $(stat -c %d .) == $(stat -c %d "$work") && -O . ]]; then
      xargs -0 -r cp --parents --link -t "$work" -- <"$work/.files"
    else
      xargs -0 -r cp --parents --reflink=auto -t "$work" -- <"$work/.files"
    fi
  )
  if [[ $key == CollatzFoundation ]]; then
    bash "$tools/foundation.sh" "$work" "$rev"
  fi
  # The same eight names occur in other imported proofs. Replace the
  # hardlink with a private file whenever an exact identifier changes.
  ids="$work/.conditional-inputs"
  grep -rlZF --include='*.lean' -e 'ite_eq_left' -e 'ite_eq_right' -- "$work" >"$ids" ||
    [[ $? -eq 1 ]] || die 'Cannot inspect staged conditional lemmas'
  count=0
  while IFS= read -r -d '' file; do
    [[ -f $file && ! -L $file && ! -e $file.tmp433 ]] || die 'Unexpected staged file'
    sed -f "$tools/conditionals.sed" "$file" >"$file.tmp433"
    if cmp -s -- "$file" "$file.tmp433"; then
      rm -- "$file.tmp433"
    else
      [[ $? -eq 1 && -s $file.tmp433 ]] || die 'Conditional translation failed'
      mv -T -- "$file.tmp433" "$file"
      count=$((count+1))
    fi
  done <"$ids"
  rm -- "$ids"
  printf 'Adapted conditional names in %d %s modules\n' "$count" "$key"
  printf '%s\n' "$rev" >"$work/.source-ready"
  mv -Tn -- "$work" "$src"
  [[ ! -d $work && -f $src/.source-ready ]] || die 'Failed to stage sources'
  printf 'Staged %s at %s\n' "$key" "$rev"
  exit 0
fi
[[ $mode == tables && -f $src/.source-ready ]] || die "Missing source for $key"
dir=$src/.lake/build
[[ ! -e $dir/tables && ! -L $dir/tables ]] || die 'Existing proposals left untouched'
mkdir -p "$dir"
work=$(mktemp -d "$dir/.proposal.XXXXXXXX")
trap 'rm -rf -- "$work"' EXIT
cd "$work"
mkdir results
case "$key" in
  CollatzPairs)
    space $((9*1024*1024*1024))
    c++ -std=c++17 -O3 "$tools/Prices.cpp" -o prices
    ./prices "$src" >prices.bin
    exact prices.bin 116785152
    c++ -std=c++17 -O3 "$src/witness/survival.cpp" -o survival
    ./survival
    mkdir -p results/SafeRows/pages
    for r in {0..5}; do for x in {0..17}; do
      stem=r${r}x${x}
      exact "$stem.dat" 36384768
      exact "$stem.root" 331776
      mv -- "$stem.dat" "$stem.root" results/SafeRows/pages/
    done; done ;;
  CollatzSources|CollatzInterval)
    if [[ $key == CollatzSources ]]; then
      depth=17; high=13; length=57404376; label=PlusD
    else
      depth=18; high=9; length=172195632; label=WideD
    fi
    space $(((high+1)*12*length))
    cc -std=c11 -O3 "-DPOWER_HEIGHT=$depth" "$src/witness/power.c" -o power
    mkdir results/pack
    ./power --stream | split -b "$length" -d -a 3 - chunk
    index=0
    for ((c=high;c>=0;c--)); do for j in {0..11}; do
      printf -v input 'chunk%03d' "$index"
      printf -v output '%s%02d%02d.bin' "$label" "$c" "$j"
      exact "$input" "$length"
      mv -- "$input" "results/pack/$output"
      index=$((index+1))
    done; done
    if compgen -G 'chunk*' >/dev/null; then die 'Unexpected trailing packet'; fi ;;
  *) die "No table rule for $key" ;;
esac
cp "$src/.source-ready" results/.ready433
mv -Tn results "$dir/tables"
[[ ! -d results && -f $dir/tables/.ready433 ]] || die "Failed to commit tables for $key"
printf 'Integer proposals ready for %s. Lean verification pending.\n' "$key"
