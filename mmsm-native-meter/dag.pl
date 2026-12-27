#!/usr/bin/perl
# Validate the boundary-limited ExportDag output. Emit small statistics, no terms.
use strict;
use warnings;
use JSON::PP qw(decode_json);
my ($module, $root, $file) = @ARGV;
open my $fh, '<:raw', $file or die "$file: $!";
# Read the fixed ExportDag envelope and footer without materializing the
# foundation-sized graph a second time. Check against the project subgraph.
if (@ARGV == 4) {
    my $summary_file = $ARGV[3];
    my $size = -s $fh;
    my $window = $size < 4096 ? $size : 4096;
    read($fh, my $head, $window) == $window or die "Short graph header\n";
    seek($fh, -$window, 2) or die "Missing graph footer\n";
    read($fh, my $tail, $window) == $window or die "Short graph footer\n";
    die "Invalid uncut graph root\n" unless index($head,
        qq|{"root_module":"$module","roots":["$root"],"skip_prefixes":[],"nodes":[{"name":"$root","kind":"theorem","module":"$module",|) == 0;
    my ($last) = $tail =~ /"external_boundary_count":0,"summary":(\{[^{}]*\})\}\s*\z/;
    die "Missing full summary or unexpected boundary\n" unless defined $last;
    my $totals = decode_json($last);
    open my $prior, '<:raw', $summary_file or die "Project summary: $!";
    my $first = <$prior>;
    $first =~ s/^MMSM_DAG_RESULT // or die "Missing project summary\n";
    my $cut = decode_json($first);
    for my $field (qw(nodes edges modules)) {
        die "Full graph smaller than project graph\n"
            unless defined $totals->{$field} && $totals->{$field} >= $cut->{$field};
    }
    print "MMSM_FULL_GRAPH_RESULT ", JSON::PP->new->ascii->canonical->encode({
        %$totals, root => $root, external_declarations => 0, bytes => $size
    }), "\n";
    exit 0;
}
my $g = decode_json(do { local $/; <$fh> });
close $fh;
my $nodes = $g->{nodes};
die "Wrong selection\n" unless $g->{root_module} eq $module &&
    @{$g->{roots}} == 1 && $g->{roots}[0] eq $root &&
    join(",", @{$g->{skip_prefixes}}) eq "Init,Std,Lean,Mathlib" &&
    @$nodes && $nodes->[0]{name} eq $root && $nodes->[0]{module} eq $module &&
    $nodes->[0]{kind} eq "theorem" && @{$nodes->[0]{deps}};

my (%by_name, %kind, %modules, %group, %dependencies, %parents, %depth);
my ($edges, $boundary_refs) = (0, 0);
for my $node (@$nodes) {
    my ($name, $mod, $kind) = @$node{qw(name module kind)};
    die "Duplicate node $name\n" if exists $by_name{$name};
    $by_name{$name} = $node;
    ++$kind{$kind};
    ++$modules{$mod};
    my ($family) = split /\./, $mod;
    ++$group{$family};
    $dependencies{$name} = scalar @{$node->{deps}};
    $edges += $dependencies{$name};
    $boundary_refs += $node->{external_dep_count};
    for my $dep (@{$node->{deps}}) { push @{$parents{$dep}}, $name }
}
die "Missing dependency\n" if grep { !exists $by_name{$_} } keys %parents;
my $summary = $g->{summary};
die "Graph totals differ\n" unless @$nodes == $summary->{nodes} && $edges == $summary->{edges}
    && keys(%modules) == $summary->{modules} && @{$g->{modules}} == keys(%modules);
for my $mod (@{$g->{modules}}) {
    die "Module count mismatch\n" unless $mod->{decl_count} == $modules{$mod->{module}};
}
# Longest path in edges, including each reachable declaration only once in the graph.
my @queue = grep { !$dependencies{$_} } keys %by_name;
for (my $i=0; $i < @queue; ++$i) {
    my $name = $queue[$i];
    my $next = 1 + ($depth{$name} // 0);
    for my $p (@{$parents{$name} // []}) {
        $depth{$p} = $next if ($depth{$p} // 0) < $next;
        push @queue, $p if --$dependencies{$p} == 0;
    }
}
my $json = JSON::PP->new->ascii->canonical;
# If a dependency cycle is present we still report the graph, never a false DAG depth.
my $acyclic = @queue == @$nodes;
my @largest = sort { $modules{$b} <=> $modules{$a} || $a cmp $b } keys %modules;
splice @largest, 12 if @largest > 12;
print "MMSM_DAG_RESULT ", $json->encode({
    %$summary, root => $root, root_dependencies => $nodes->[0]{deps},
    prefixes_excluded => $g->{skip_prefixes}, external_declarations => $g->{external_boundary_count},
    external_references => $boundary_refs, acyclic => $acyclic ? JSON::PP::true : JSON::PP::false,
    longest_path_edges => $acyclic ? $depth{$root} : undef, kinds => \%kind, families => \%group,
    largest_modules => [map { [$_, $modules{$_}] } @largest]
}), "\n";
# Let the log reader recover module edges without a binary upload.
for my $m (@{$g->{modules}}) {
    print "MMSM_DAG_MODULE ", $json->encode([$m->{module}, $m->{decl_count}, $m->{imports_in_cone}]), "\n";
}
