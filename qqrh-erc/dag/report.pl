#!/usr/bin/perl
# Dependency diagnostics for the private job log. Keep the actual files on E.
use strict;
use warnings;
use JSON::PP qw(decode_json);
use Encode qw(decode_utf8);
my ($out, $mode) = @ARGV;
die "Require output directory and report mode\n"
    unless @ARGV == 2 && -d $out && $mode =~ /\A(?:source|declaration)\z/;
my $json = JSON::PP->new->ascii->canonical;
my $source = $mode eq "source";
my $file = $source ? "import_dag.json" : "dag.json";
open my $fh, '<:raw', "$out/$file" or die "$file: $!";
my $g = decode_json(do { local $/; <$fh> });
close $fh;
my $paired = !$source && $g->{root_module} eq "RHRed.FitRoute";
die "Wrong module\n" unless $paired || $g->{root_module} eq 'QQRH_PartA.Combined';
my $root = $paired ? "RHRed.Twist.viaPaired" : "QQRHPrimeRootArithmetic.PartA.partAB";
my $modules = $source ? $g->{nodes} : $g->{modules};
my $key = $source ? "imports" : "imports_in_cone";
my (%index, %degree, %rev);
for my $i (0 .. $#$modules) {
    my $m = $modules->[$i]{module};
    die "Duplicate module\n" if exists $index{$m};
    $index{$m} = $i;
}
for my $m (@$modules) {
    $degree{$m->{module}} = scalar @{$m->{$key}};
    for my $d (@{$m->{$key}}) {
        die "Unknown dependency\n" unless exists $index{$d};
        push @{$rev{$d}}, $m->{module};
    }
}
my @queue = sort grep { !$degree{$_} } keys %degree;
for (my $i = 0; $i < @queue; ++$i) {
    for my $m (sort @{$rev{$queue[$i]} // []}) {
        push @queue, $m if --$degree{$m} == 0;
    }
}
die "Module cycle or missing root\n"
    unless @queue == @$modules && exists $index{$g->{root_module}};
my $order = $source ? "import_order.txt" : "cone_modules.txt";
open my $of, '>:encoding(UTF-8)', "$out/$order" or die "$order: $!";
print $of "$_\n" for @queue;
close $of or die "close order: $!";
my ($live,$other,$live_lines,$other_lines) = (0,0,0,0);
my $outside = $source ? "outside_imports.tsv" : "outside_cone.tsv";
if (open my $inv, '<:raw', "$out/source-files.tsv") {
    open my $dead, '>:raw', "$out/$outside" or die "$outside: $!";
    while (my $line = <$inv>) {
        my ($mod, $path, $loc) = split /\t/, $line;
        if (exists $index{decode_utf8($mod)}) {
            ++$live; $live_lines += $loc;
        } else {
            ++$other; $other_lines += $loc;
            print $dead $line;
        }
    }
    close $dead or die "close outside list: $!";
    close $inv;
}
print "QQRH_FILES $mode matched=$live lines=$live_lines outside=$other outside_lines=$other_lines\n" unless $paired;
# Indexed, line-bounded JSON diagnostics. No source, proof terms or binaries.
sub row {
    my ($tag, $value) = @_;
    my $data = $json->encode($value);
    while (length $data > 4000) {
        print "QQRH_ROW $tag+ ", substr($data,0,4000,''), "\n";
    }
    print "QQRH_ROW $tag $data\n";
}
my %header = %$g;
delete @header{qw(nodes modules)};
if ($source) {
    row("source", \%header);
    row("import", $_) for @$modules;
    print "QQRH_END source ", scalar(@queue), "\n";
    exit 0;
}
my $nodes = $g->{nodes};
die "Incorrect theorem or missing body\n"
    unless @{$g->{roots}} == 1 && $g->{roots}[0] eq $root
    && $nodes->[0]{name} eq $root && $nodes->[0]{module} eq $g->{root_module}
    && $nodes->[0]{kind} eq "theorem" && @{$nodes->[0]{deps}};
my (%id, %fan);
for my $i (0 .. $#$nodes) {
    my $name = $nodes->[$i]{name};
    die "Duplicate declaration\n" if exists $id{$name};
    $id{$name} = $i;
}
if ($paired) {
    for my $d (qw(RHRed.Twist.fromPaired RHRed.Twist.singletonSupply RHRed.Twist.fromLifts
                  exists_isFitFamily Data.exists_family_covolumeSq_le)) {
        die "Expected dependency $d\n" unless exists $id{$d};
    }
}
row("dag", \%header);
row("module", $_) for @$modules;
my $edges = 0;
for my $n (@$nodes) {
    die "Unknown module\n" unless exists $index{$n->{module}};
    my @deps;
    for my $d (@{$n->{deps}}) {
        die "Unknown declaration\n" unless exists $id{$d};
        push @deps, $id{$d};
        ++$fan{$d};
    }
    $edges += @deps;
    row("node", [$id{$n->{name}}, $n->{name}, $n->{kind}, $index{$n->{module}},
                 $n->{external_dep_count}, \@deps]);
}
die "Summary mismatch\n" unless @$nodes == $g->{summary}{nodes} &&
    $edges == $g->{summary}{edges} && @$modules == $g->{summary}{modules};
my @rank = sort { $fan{$b} <=> $fan{$a} || $a cmp $b } keys %fan;
splice @rank, 20 if @rank > 20;
row("fanin", [map { [$_, $fan{$_}] } @rank]);
print "QQRH_END declaration ", scalar(@$nodes), " $edges ", scalar(@queue), "\n";
