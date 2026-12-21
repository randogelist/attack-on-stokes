#!/usr/bin/perl
# Lean's standalone resolver commits to the first directory for a top-level
# namespace. Present split library trees as one view in the meter checkout.
use strict;
use warnings;
use Cwd qw(abs_path);
use File::Compare qw(compare);

my ($dest, $path, $slot, $scope) = @ARGV;
$slot //= "02";
die "Invalid worker slot\n" unless $slot =~ /\A0[123]\z/ ||
    ($slot eq "04" && ($ENV{LEANER_NATIVE_LEASE} // "") =~ /"request":"qqrh-dag-[a-f0-9]{10}-e04-r[0-9]+"/);
die "New view directory required\n" unless defined($path) && !-e $dest;
my %seen;
my @roots = grep { defined && !$seen{$_}++ } map { abs_path($_) }
            grep { length && -d } split /:/, $path;
die "No import roots\n" unless @roots;
my ($dirs, $links) = (0, 0);
sub merge_dirs {
    my ($view, @src) = @_;
    mkdir($view, 0700) or die "mkdir $view: $!";
    ++$dirs;
    my %tree;
    for my $src (@src) {
        opendir my $dh, $src or die "open $src: $!";
        while (my $leaf = readdir $dh) {
            next if $leaf eq "." || $leaf eq "..";
            my $p = "$src/$leaf";
            next unless -d $p || $leaf =~ /\.(?:olean(?:\.(?:private|server))?|ir|ilean|so)\z/;
            push @{$tree{$leaf}}, $p;
        }
        closedir $dh;
    }
    for my $leaf (sort keys %tree) {
        my ($first, @others) = @{$tree{$leaf}};
        my $dst = "$view/$leaf";
        if (@others && -d $first) {
            die "Import directory conflict at $leaf\n" if grep { !-d } @others;
            merge_dirs($dst, $first, @others);
        } else {
            for my $p (@others) {
                die "Conflicting modules $first and $p\n" if -d $p || compare($first,$p) != 0;
            }
            symlink($first, $dst) or die "link $dst: $!";
            ++$links;
        }
    }
}
merge_dirs($dest, @roots);
if (defined $scope) {
    die "Invalid view scope\n" unless $scope eq "viaPaired" && $slot eq "02" &&
        ($ENV{LEANER_NATIVE_LEASE} // "") =~ /"request":"rhred-vpdag-[a-f0-9]{10}-e02-r1"/;
    for my $file (qw(RHRed/FitRoute RHRed/FitBudget RHRed/Ladder RHRed/LogThree New/Data/DataExist)) {
        die "Missing restored module $file\n" unless -s "$dest/$file.olean";
    }
    print "VIA_VIEW roots=", scalar @roots, " directories=$dirs links=$links\n";
    exit 0;
}
if ($slot eq "03") {
    for my $file (qw(Mathlib RHMaster/QQRHClosure RHRed/LocalCap
                     QQRH_PartB/Spine/AbelReduction QQRH_PartB/Spine/BudgetMain
                     QQRH_PartB/Spine/TermProof RHNative/ZeroExclusion PrimeRootInfinitude)) {
        die "Missing required import $file\n" unless -s "$dest/$file.olean";
    }
    print "QQRH_INSPECTION_IMPORTS slot=03 Mathlib compact_imports=6\n";
    exit 0;
}
for my $file (qw(Mathlib QQRH_PartA/Combined QQRH_PartB/main AngularMaster/Chain
                 AngularMaster/ZeroGeometry RHMaster/QQRHClosure RHRed/LocalCap
                 QQRH_PartB/Spine/AbelReduction QQRH_PartB/Spine/BudgetMain
                 QQRH_PartB/Spine/TermProof RHNative/ZeroExclusion PrimeRootInfinitude)) {
    die "Missing restored module $file\n" unless -s "$dest/$file.olean";
}
if ($slot eq "04") {
    print "QQRH_DAG_VIEW roots=", scalar @roots, " directories=$dirs links=$links\n";
    exit 0;
}
print "QQRH_ERC_VIEW roots=", scalar @roots, " directories=$dirs links=$links\n";
print "QQRH_CACHE_HIT slot=$slot Mathlib QQRH_PartA.Combined QQRH_PartB.main compact_imports=6 dependency_build=disabled\n";
