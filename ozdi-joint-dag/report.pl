#!/usr/bin/perl
# Preserve the original JSON on E. Return indexed declaration diagnostics
# to the private job log, without proof terms, source or build artifacts.
use strict;
use warnings;
use JSON::PP qw(decode_json);
my ($path, $id, $module, $root) = @ARGV;
die "Unknown root\n" unless @ARGV == 4 && $id =~ /\A(?:T05|Z01)\z/;
open my $in, '<:raw', $path or die "$path: $!";
my $g = decode_json(do { local $/; <$in> });
close $in;
my $nodes = $g->{nodes};
my $modules = $g->{modules};
my $s = $g->{summary};
die "Incorrect root\n" unless $g->{root_module} eq $module &&
    @{$g->{roots}} == 1 && $g->{roots}[0] eq $root &&
    $nodes->[0]{name} eq $root && $nodes->[0]{module} eq $module &&
    $nodes->[0]{kind} eq "theorem" && @{$nodes->[0]{deps}};
my (%mod, %decl);
for my $i (0 .. $#$modules) {
    my $m = $modules->[$i]{module};
    die "Duplicate module\n" if exists $mod{$m};
    $mod{$m} = $i;
}
for my $i (0 .. $#$nodes) {
    my $name = $nodes->[$i]{name};
    die "Repeated name\n" if exists $decl{$name};
    $decl{$name} = $i;
}
die "Missing shared leading term\n"
    unless exists $decl{'Secondgen.Admission.OZDIAsym.FixedOrderZero.specialize_eventually_ne'};
my $json = JSON::PP->new->ascii->canonical;
my $seq = 0;
sub row {
    my ($tag, $value) = @_;
    my $data = $json->encode($value);
    while (length $data > 3500) {
        print "JOINT_ROW $id ", $seq++, " $tag+ ", substr($data,0,3500,''), "\n";
    }
    print "JOINT_ROW $id ", $seq++, " $tag $data\n";
}
my %header = %$g;
delete @header{qw(nodes modules)};
row("header", \%header);
row("module", $_) for @$modules;
my $edges = 0;
for my $n (@$nodes) {
    die "Unknown module\n" unless exists $mod{$n->{module}};
    my @deps;
    for my $d (@{$n->{deps}}) {
        die "Unknown dependency\n" unless exists $decl{$d};
        push @deps, $decl{$d};
    }
    $edges += @deps;
    row("node", [$decl{$n->{name}}, $n->{name}, $n->{kind}, $mod{$n->{module}},
                $n->{external_dep_count}, \@deps]);
}
die "Totals disagree\n" unless @$nodes == $s->{nodes} && @$modules == $s->{modules} &&
    $edges == $s->{edges};
print "JOINT_END $id $seq $s->{nodes} $edges $s->{modules}\n";
