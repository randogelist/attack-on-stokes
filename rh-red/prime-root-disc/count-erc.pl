# Native reader for compact LeanExport 3.1.0, adapted from LEANEXPORT_ERC.txt.
use strict;
use warnings;
my $t=shift or die "Missing root selector\n";
my ($records,$entries,$root)=(0,0,0);
my (%count,%axioms);
my @names=("");
while (<STDIN>) {
  ++$records;
  if ($records==1) {
    die "Unexpected metadata\n" unless /^\{"meta":/ &&
      /"lean":\{[^{}]*"version":"4\.33\.0"/ &&
      /"format":\{[^{}]*"version":"3\.1\.0"/;
    print "METADATA $_";
    next;
  }
  if (/^\{"(?:in|str|num)":/) {
    my ($i)=/"in":(\d+)/; my ($p)=/"pre":(\d+)/;
    my ($s)=/"str":"((?:[^"\\]|\\.)*)"/;
    if (!defined $s) { ($s)=/"i":(\d+)/ }
    elsif ($s =~ /[.\s]/ || $s =~ /^\d/) { $s="\xc2\xab$s\xc2\xbb" }
    die "Invalid name\n" unless defined $s && defined $p && defined $names[$p] && $i==@names;
    $names[$i]=($p?"$names[$p].":"").$s;
  } elsif (/^\{"(thm|axiom|def|opaque|quot|inductive)":/) {
    my $k=$1;
    while (/"name":(\d+)/g) {
      my $x=$names[$1] // die "Unresolved name\n";
      ++$count{$k}; ++$entries;
      if ($k eq "axiom") { ++$axioms{$x}; print "AXIOM $x\n"; }
      $root=$records if $k eq "thm" && $x eq $t && /"type":\d+/ && /"value":\d+/;
    }
  } elsif (!/"(?:il|ie)":\d+/) {
    die "Unexpected record $records\n";
  }
}
die "Missing final theorem record\n" unless $root && $root==$records;
die "Unexpected axiom set\n" unless join(",",sort keys %axioms) eq "Classical.choice,Quot.sound,propext" && $count{axiom}==3;
print "ROOT_FOUND $t\nEXPORT_RECORDS $records\nDECLARATION_ENTRIES $entries\n";
for (qw(thm def inductive opaque quot axiom)) { printf "%s %d\n",$_,$count{$_}//0 }
