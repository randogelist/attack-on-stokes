#!/usr/bin/perl
use strict;
use warnings;
use JSON::PP qw(decode_json);
my $out = shift;
my $mode = shift // '';
die "Unknown selection" unless $mode =~ /\A(?:compact(?:-ab)?)?\z/;
my %seen;
open my $log, '<', "$out/compare.log" or die $!;
while (<$log>) {
    die "Invalid count row: $_" unless
      /^QQRH_COUNT theorem=QQRHPrimeRootArithmetic\.(PartA|Reduced|Compact)\.(partAB|unified) records=(\d+) names=(\d+) levels=(\d+) exprs=(\d+) declaration_records=(\d+) traversal_ms=(\d+) axioms=#\[([^\]]*)\]\s*$/;
    my ($route, $leaf, $n, $names, $levels, $exprs, $decls, $ms, $axs) = ($1,$2,$3,$4,$5,$6,$7,$8,$9);
    die "Duplicate selector" if exists $seen{$route}{$leaf};
    die "Invalid record count" unless $n == 1 + $names + $levels + $exprs + $decls && $decls;
    die "Unexpected axiom set: $axs" unless
      join(',', sort split /,\s*/, $axs) eq 'Classical.choice,Quot.sound,propext';
    $seen{$route}{$leaf} = [$n, $ms];
}
if ($mode) {
    die "Unexpected route" unless keys(%seen) == 1 && exists $seen{Compact};
    my @leaves = $mode eq 'compact-ab' ? ('partAB') : qw(unified partAB);
    die "Unexpected number of roots" unless keys(%{$seen{Compact}}) == @leaves;
    for my $leaf (@leaves) {
        my $v = $seen{Compact}{$leaf} // die "Missing Compact.$leaf";
        print "QQRH_COMPACT leaf=$leaf candidate=$v->[0] traversal_ms=$v->[1]\n";
    }
    exit 0;
}
if (-s "$out/reference.log") {
    open my $refs, '<', "$out/reference.log" or die $!;
    while (<$refs>) {
        s/^QQRH_ERC_RESULT // or die "Bad reference";
        my $j = decode_json($_);
        my ($leaf) = $j->{theorem} =~ /^QQRHPrimeRootArithmetic\.PartA\.(partAB|unified)$/;
        die "Archived export mismatch" unless $leaf && $j->{module} eq 'QQRH_PartA.Combined'
          && $j->{erc} == $j->{root_record} && $j->{erc} == $seen{PartA}{$leaf}[0];
        print "QQRH_REFERENCE matched=$leaf records=$j->{erc}\n";
    }
}
for my $leaf (qw(unified partAB)) {
    my ($a, $b) = map { $seen{$_}{$leaf} // die "Missing $_.$leaf" } qw(PartA Reduced);
    printf "QQRH_DELTA leaf=%s baseline=%d candidate=%d saved=%d baseline_ms=%d candidate_ms=%d\n",
       $leaf, $a->[0], $b->[0], $a->[0]-$b->[0], $a->[1], $b->[1];
}
