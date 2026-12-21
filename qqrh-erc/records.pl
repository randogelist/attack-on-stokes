#!/usr/bin/perl
# Read compact LeanExport 3.1.0, with one metadata header and one selected root.
use strict;
use warnings;
use JSON::PP qw(decode_json encode_json);
use List::Util qw(sum);

my ($want, $lines, $raw, $compressed) = @ARGV;
die "Wrong selector\n" unless $want =~ /^QQRHPrimeRootArithmetic\.PartA\.(?:partAB|unified)\z/;
for ($lines, $raw, $compressed) { die "Missing byte or line count\n" unless /^\d+\z/ && $_ > 0 }
my ($n, $bytes, $exprs, $levels) = (0, 0, 0, 1);
my @names = ("");
my @axioms;
my %counts = map { $_ => 0 } qw(thm def opaque quot inductive axiom);
my ($meta, $root, $root_type, $root_value);
my $module = "QQRH_PartA.Combined";

while (<STDIN>) {
    ++$n;
    $bytes += length;
    die "Broken line $n\n" unless /^\{.*\}\n\z/;
    if ($n == 1) {
        $meta = decode_json($_)->{meta};
        die "Unexpected exporter metadata\n"
          unless $meta->{lean}{version} eq "4.33.0" &&
                 $meta->{format}{version} eq "3.1.0" &&
                 $meta->{exporter}{version} eq "3.1.0";
        next;
    }
    # Expressions and levels dominate the stream. Check their indexes without
    # decoding entire expression trees or retaining them in memory.
    if (/(?:^\{|,)"ie":(\d+)(?=,|\})/) {
        die "Expression index at $n\n" unless $1 == $exprs++;
        next;
    }
    if (/(?:^\{|,)"il":(\d+)(?=,|\})/) {
        die "Level index at $n\n" unless $1 == $levels++;
        next;
    }
    my $r = decode_json($_);
    if (exists $r->{in}) {
        my $a = $r->{str} // $r->{num};
        my $p = $a->{pre};
        my $s = $a->{str} // $a->{i};
        die "Bad name at $n\n" unless defined($s) && defined($p) && defined($names[$p])
                                  && $r->{in} == @names;
        $s = "«$s»" if exists($a->{str}) && $s =~ /[.\s]|^\d/;
        push @names, ($p ? "$names[$p]." : "") . $s;
        next;
    }
    my ($k) = keys %$r;
    die "Unexpected record at $n\n" unless keys(%$r) == 1 && exists $counts{$k};
    my $d = $r->{$k};
    # One grouped inductive record can introduce several declarations.
    my @entries = $k eq "inductive" ? (map { @{$d->{$_}} } qw(types ctors recs)) : ($d);
    die "Empty declaration at $n\n" unless @entries;
    for my $e (@entries) {
        my $id = $e->{name};
        die "Unresolved declaration at $n\n" unless defined($id) && $id > 0 && defined $names[$id];
        my $name = $names[$id];
        ++$counts{$k};
        push @axioms, $name if $k eq "axiom";
        next unless $name eq $want;
        die "Invalid or duplicate root at $n\n" if $root || $k ne "thm";
        ($root, $root_type, $root_value) = ($n, $e->{type}, $e->{value});
        for ($root_type, $root_value) {
            die "Bad theorem reference at $n\n" unless defined && /^\d+\z/ && $_ < $exprs;
        }
    }
}
die "Count mismatch\n" unless $n == $lines && $bytes == $raw;
die "Requested theorem is not the final record\n" unless $root && $root == $n;
print "QQRH_ERC_RESULT ", encode_json({
    module => $module, theorem => $want, root_record => $root,
    type_ref => $root_type, value_ref => $root_value, erc => $n,
    raw_bytes => $bytes, compressed_bytes => 0 + $compressed,
    declarations => sum(values %counts), counts => \%counts, axioms => [sort @axioms],
    lean => $meta->{lean}{version}, format => $meta->{format}{version},
    exporter => $meta->{exporter}{name}, exporter_version => $meta->{exporter}{version}
}), "\n";
