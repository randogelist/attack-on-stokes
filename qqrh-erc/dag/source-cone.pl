#!/usr/bin/perl
# Read from qqrh-part-a. Restrict discovery to the local Lean library roots
# declared by this project's pinned TOML files, including split namespaces.
use strict;
use warnings;
use Cwd qw(abs_path);
use Encode qw(decode_utf8);
use File::Find qw(find);
use JSON::PP qw(decode_json);

my ($out) = @ARGV;
die "Usage: source-cone.pl OUTPUT_DIR\n" unless @ARGV == 1 && -d $out;
my $repo = abs_path('..');
my $root = 'QQRH_PartA.Combined';
my (%files, %scanned);

sub read_text {
    my ($path) = @_;
    open my $fh, '<:raw', $path or die "open $path: $!";
    local $/;
    return scalar <$fh>;
}

sub local_dir {
    my ($path) = @_;
    my $real = abs_path($path);
    die "Invalid source directory $path\n"
        unless defined $real && -d $real && index($real, "$repo/") == 0;
    return $real;
}

sub register_file {
    my ($src, $file) = @_;
    return unless -f $file && $file =~ /\.lean\z/;
    die "Unexpected source link $file\n" if -l $file;
    my $mod = substr($file, length($src)+1, -5);
    $mod =~ tr|/|.|;
    my $rel = substr($file, length($repo)+1);
    die "Conflicting sources for $mod: $files{$mod} and $rel\n"
        if exists $files{$mod} && $files{$mod} ne $rel;
    $files{$mod} = $rel;
}

sub register_root {
    my ($src, $prefix) = @_;
    die "Invalid source root $prefix\n" unless $prefix =~ /\A[\w']+(?:\.[\w']+)*\z/;
    $prefix =~ tr|.|/|;
    my $dir = "$src/$prefix";
    return if $scanned{$dir}++;
    register_file($src, "$dir.lean");
    return unless -d $dir && !-l $dir;
    find({no_chdir => 1, wanted => sub {
        if (-d $_) {
            $File::Find::prune = 1 if m{/\.[^/]+\z};
        } else {
            register_file($src, $_);
        }
    }}, $dir);
}

# Narrow parser for the checked project lakefiles. Library roots default
# to the library name. Package-level srcDir is relative to the package.
sub src_dir {
    return $_[0] =~ /^\s*srcDir\s*=\s*"([^"]+)"/m ? $1 : '.';
}
my $manifest = decode_json(read_text('lake-manifest.json'));
die "Unexpected root package\n" unless $manifest->{name} eq 'QQRHPartA';
for my $pkg ({dir=>'.', type=>'path', name=>'QQRHPartA'}, @{$manifest->{packages}}) {
    next if $pkg->{name} eq 'NativeMathlib433' || $pkg->{type} ne 'path';
    my $dir = local_dir($pkg->{dir});
    my $cfg = read_text("$dir/lakefile.toml");
    $cfg =~ s/^[ \t]*\#.*$//mg;
    my ($head) = split /^\[/m, $cfg, 2;
    my $src = local_dir("$dir/" . src_dir($head));
    while ($cfg =~ /^\[\[lean_lib\]\](.*?)(?=^\[|\z)/gms) {
        my $lib = $1;
        my ($name) = $lib =~ /^\s*name\s*=\s*"([^"]+)"/m;
        die "Unnamed library in $dir\n" unless defined $name;
        my $base = local_dir("$src/" . src_dir($lib));
        my ($roots) = $lib =~ /^\s*roots\s*=\s*\[([^\]]*)\]/m;
        my @names = defined $roots ? ($roots =~ /"([^"]+)"/g) : ($name);
        register_root($base, $_) for @names;
    }
}

# Strip nested comments before interpreting import headers. Never inspect
# theorem bodies, string literals or commented-out imports as dependencies.
sub imports {
    my ($data, $path) = @_;
    $data =~ s/\A\xef\xbb\xbf//;
    my (@deps, %seen);
    my $depth = 0;
    pos($data) = 0;
    while (pos($data) < length($data)) {
        if ($depth) {
            $data =~ /\G.*?(\/-|-\/)/gcs or die "Unclosed header comment in $path\n";
            $depth += $1 eq '/-' ? 1 : -1;
        } elsif ($data =~ /\G\/-/gc) {
            ++$depth;
        } elsif ($data =~ /\G(?:\s+|--[^\n]*|(?:module|prelude)\b|set_option\b[^\n]*)/gc) {
            next;
        } elsif ($data =~ /\G(?:(?:public|meta|private)\s+)*import\s+(?:all\s+)?((?:«[^»]+»|[\w'\x80-\xff]+)(?:\.(?:«[^»]+»|[\w'\x80-\xff]+))*)/gc) {
            my $mod = $1;
            $mod =~ s/«(.*?)»/$1/g;
            push @deps, $mod unless $seen{$mod}++;
        } else {
            die "Unsupported import in $path\n" if $data =~ /\G(?:(?:public|meta|private)\s+)*import\b/gc;
            last;
        }
    }
    return @deps;
}

die "Root $root not found\n" unless exists $files{$root};
my %loc;
open my $list, '>:raw', "$out/source-files.tsv" or die "source-files.tsv: $!";
for my $mod (sort keys %files) {
    my $s = read_text("$repo/$files{$mod}");
    $loc{$mod} = ($s =~ tr/\n//) + ($s =~ /[^\n]\z/ ? 1 : 0);
    print $list "$mod\t$files{$mod}\t$loc{$mod}\n" or die "write inventory: $!";
}
close $list or die "close inventory: $!";
my @queue = ($root);
my %seen = ($root => 1);
my (@nodes, %external);
my $lines = 0;
for (my $i = 0; $i < @queue; ++$i) {
    my $mod = $queue[$i];
    my $rel = $files{$mod};
    my @deps;
    for my $imp (imports(read_text("$repo/$rel"), $rel)) {
        if (exists $files{$imp}) {
            push @deps, decode_utf8($imp);
            push @queue, $imp unless $seen{$imp}++;
        } else {
            $external{$imp} = 1;
        }
    }
    $lines += $loc{$mod};
    push @nodes, {module=>decode_utf8($mod), path=>decode_utf8($rel), loc=>$loc{$mod}, imports=>\@deps};
}
die "Root import header missing\n" unless @{$nodes[0]{imports}};
my $count = scalar keys %files;
my $report = {
    root_module=>$root, nodes=>\@nodes, cone_modules=>scalar(@nodes), cone_loc=>$lines,
    total_repo_lean_files=>$count, unreachable_lean_files=>$count-@nodes,
    external_imports=>[map {decode_utf8($_)} sort keys %external],
    graph_kind=>'source_imports', path_base=>'attack-on-stokes',
    inventory_scope=>'Configured local library roots in qqrh-part-a and its path dependencies, excluding NativeMathlib433',
};
open my $fh, '>:raw', "$out/import_dag.json" or die "import_dag.json: $!";
print $fh JSON::PP->new->canonical->utf8->encode($report), "\n" or die "write import graph: $!";
close $fh or die "close import graph: $!";
printf "QQRH_SOURCE modules=%d files=%d loc=%d external=%d\n", scalar(@nodes), $count, $lines, scalar(keys %external);
