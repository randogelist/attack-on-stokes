/*
 * ZETA7 recursive Lean source editor / closure collector.
 * C11, standard library only (plus mkdir compatibility).
 *
 * Recursively follows Lean imports, copies every resolved source module into
 * a private output tree, supports explicitly reviewed text edits, and writes
 * a closure inventory. It never edits repository source files or runs Lean.
 */

#ifndef _WIN32
#ifndef _DEFAULT_SOURCE
#define _DEFAULT_SOURCE
#endif
#endif

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <ctype.h>
#include <errno.h>
#include <sys/stat.h>

#ifdef _WIN32
#include <direct.h>
#ifndef S_IFDIR
#define S_IFDIR _S_IFDIR
#endif
#ifndef S_IFMT
#define S_IFMT _S_IFMT
#endif
#define z7_mkdir(p) _mkdir(p)
#else
#include <unistd.h>
#define z7_mkdir(p) mkdir((p), 0777)
#endif

#define Z7_MAX_LINE 16384

typedef struct { char *prefix; char *path; } Root;
typedef struct { char *module; } Entry;
typedef struct { char *source; char *destination; } CopyRule;
typedef struct { char *scope; char *find; char *replace; } EditRule;
typedef struct { char *name; int state; char *source; char *destination; } Module;
typedef struct { char *name; } Name;

typedef struct {
    Root *roots; size_t root_count, root_cap;
    Entry *entries; size_t entry_count, entry_cap;
    CopyRule *copies; size_t copy_count, copy_cap;
    EditRule *edits; size_t edit_count, edit_cap;
} Config;

typedef struct {
    Module *modules; size_t module_count, module_cap;
    Name *core; size_t core_count, core_cap;
    Name *unresolved; size_t unresolved_count, unresolved_cap;
} Run;

static char *dup_s(const char *s) {
    size_t n = strlen(s) + 1;
    char *p = (char *)malloc(n);
    if (p) memcpy(p, s, n);
    return p;
}

static void normalize(char *s) {
    for (; *s; ++s) if (*s == '\\') *s = '/';
}

static char *trim(char *s) {
    char *e;
    while (*s && isspace((unsigned char)*s)) ++s;
    e = s + strlen(s);
    while (e > s && isspace((unsigned char)e[-1])) --e;
    *e = '\0';
    return s;
}

static int safe_relative(const char *p) {
    const char *q = p;
    if (!p || !*p || *p == '/' || *p == '\\' || (isalpha((unsigned char)p[0]) && p[1] == ':')) return 0;
    while (*q) {
        const char *start;
        size_t n;
        while (*q == '/' || *q == '\\') ++q;
        start = q;
        while (*q && *q != '/' && *q != '\\') ++q;
        n = (size_t)(q - start);
        if (n == 2 && start[0] == '.' && start[1] == '.') return 0;
        if (n == 1 && start[0] == '.') return 0;
    }
    return 1;
}

static int valid_module_name(const char *s) {
    int need_segment = 1;
    const unsigned char *p = (const unsigned char *)s;
    if (!s || !*s) return 0;
    for (; *p; ++p) {
        if (*p == '.') {
            if (need_segment) return 0;
            need_segment = 1;
        } else if (isalnum(*p) || *p == '_' || *p == '\'') {
            need_segment = 0;
        } else {
            return 0;
        }
    }
    return !need_segment;
}

static int grow(void **p, size_t *cap, size_t need, size_t item_size) {
    size_t n;
    void *q;
    if (*cap >= need) return 1;
    n = *cap ? *cap : 16;
    while (n < need) n *= 2;
    q = realloc(*p, n * item_size);
    if (!q) return 0;
    *p = q; *cap = n;
    return 1;
}

static char *join_path(const char *a, const char *b) {
    size_t na = strlen(a), nb = strlen(b);
    int slash = na && a[na - 1] != '/' && a[na - 1] != '\\';
    char *p = (char *)malloc(na + nb + (size_t)slash + 1);
    if (!p) return NULL;
    memcpy(p, a, na);
    if (slash) p[na++] = '/';
    while (*b == '/' || *b == '\\') ++b;
    strcpy(p + na, b);
    normalize(p);
    return p;
}

static int exists_path(const char *p) {
    struct stat st;
    return stat(p, &st) == 0;
}

static int is_dir(const char *p) {
    struct stat st;
    return stat(p, &st) == 0 && (st.st_mode & S_IFMT) == S_IFDIR;
}

static int mkdirs_for_file(const char *file_path) {
    char *p = dup_s(file_path), *q, *last;
    int ok = 1;
    if (!p) return 0;
    normalize(p);
    last = strrchr(p, '/');
    if (!last) { free(p); return 1; }
    *last = '\0';
    for (q = p; *q; ++q) {
        if (*q != '/') continue;
        if (q == p) continue;
        if (q == p + 2 && p[1] == ':') continue;
        *q = '\0';
        if (*p && z7_mkdir(p) != 0 && errno != EEXIST) ok = 0;
        *q = '/';
        if (!ok) break;
    }
    if (ok && *p && z7_mkdir(p) != 0 && errno != EEXIST) ok = 0;
    free(p);
    return ok;
}

static char *read_file(const char *path, size_t *length) {
    FILE *f = fopen(path, "rb");
    long n;
    char *data;
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    n = ftell(f);
    if (n < 0 || fseek(f, 0, SEEK_SET) != 0) { fclose(f); return NULL; }
    data = (char *)malloc((size_t)n + 1);
    if (!data) { fclose(f); return NULL; }
    if (n && fread(data, 1, (size_t)n, f) != (size_t)n) {
        free(data); fclose(f); return NULL;
    }
    data[n] = '\0';
    fclose(f);
    if (length) *length = (size_t)n;
    return data;
}

static int write_file(const char *path, const char *data, size_t n) {
    FILE *f;
    if (!mkdirs_for_file(path)) return 0;
    f = fopen(path, "wb");
    if (!f) return 0;
    if (n && fwrite(data, 1, n, f) != n) { fclose(f); return 0; }
    return fclose(f) == 0;
}

static int add_root(Config *c, const char *prefix, const char *path) {
    Root *r;
    if (!valid_module_name(prefix) || !safe_relative(path)) return 0;
    if (!grow((void **)&c->roots, &c->root_cap, c->root_count + 1, sizeof(Root))) return 0;
    r = &c->roots[c->root_count++];
    r->prefix = dup_s(prefix); r->path = dup_s(path);
    return r->prefix && r->path;
}

static int add_entry(Config *c, const char *module) {
    Entry *e;
    if (!valid_module_name(module)) return 0;
    if (!grow((void **)&c->entries, &c->entry_cap, c->entry_count + 1, sizeof(Entry))) return 0;
    e = &c->entries[c->entry_count++];
    e->module = dup_s(module);
    return e->module != NULL;
}

static int add_copy(Config *c, const char *src, const char *dst) {
    CopyRule *r;
    if (!safe_relative(src) || !safe_relative(dst)) return 0;
    if (!grow((void **)&c->copies, &c->copy_cap, c->copy_count + 1, sizeof(CopyRule))) return 0;
    r = &c->copies[c->copy_count++];
    r->source = dup_s(src); r->destination = dup_s(dst);
    return r->source && r->destination;
}

static int add_edit(Config *c, const char *scope, const char *find, const char *replace) {
    EditRule *r;
    if (!grow((void **)&c->edits, &c->edit_cap, c->edit_count + 1, sizeof(EditRule))) return 0;
    r = &c->edits[c->edit_count++];
    r->scope = dup_s(scope); r->find = dup_s(find); r->replace = dup_s(replace);
    return r->scope && r->find && r->replace;
}

static int split_tsv(char *line, char **fields, int max_fields) {
    int n = 0;
    char *p = line;
    while (n < max_fields) {
        fields[n++] = p;
        p = strchr(p, '\t');
        if (!p) break;
        *p++ = '\0';
    }
    return n;
}

static int load_map(const char *path, Config *c) {
    FILE *f = fopen(path, "rb");
    char line[Z7_MAX_LINE];
    unsigned long line_no = 0;
    if (!f) { fprintf(stderr, "Cannot open map: %s\n", path); return 0; }
    while (fgets(line, sizeof(line), f)) {
        char *v[5]; int n; char *kind;
        ++line_no;
        line[strcspn(line, "\r\n")] = '\0';
        if (!line[0] || line[0] == '#') continue;
        n = split_tsv(line, v, 5);
        kind = trim(v[0]);
        if (!strcmp(kind, "ENTRY") && n == 2) {
            if (!add_entry(c, trim(v[1]))) goto oom;
        } else if (!strcmp(kind, "ROOT") && n == 3) {
            if (!add_root(c, trim(v[1]), trim(v[2]))) goto oom;
        } else if (!strcmp(kind, "COPY") && n == 3) {
            if (!add_copy(c, trim(v[1]), trim(v[2]))) goto oom;
        } else if (!strcmp(kind, "EDIT") && n == 4) {
            if (!add_edit(c, trim(v[1]), trim(v[2]), trim(v[3]))) goto oom;
        } else {
            fprintf(stderr, "Invalid map record at line %lu\n", line_no);
            fclose(f); return 0;
        }
    }
    fclose(f);
    if (!c->entry_count || !c->root_count) {
        fprintf(stderr, "Map needs at least one ENTRY and one ROOT.\n");
        return 0;
    }
    return 1;
oom:
    fprintf(stderr, "Out of memory loading map.\n");
    fclose(f); return 0;
}

static int prefix_match(const char *name, const char *prefix) {
    size_t n = strlen(prefix);
    return !strncmp(name, prefix, n) && (name[n] == '\0' || name[n] == '.');
}

static int is_core_module(const char *name) {
    static const char *v[] = {"Init", "Lean", "Std", "Lake", "Compiler"};
    size_t i;
    for (i = 0; i < sizeof(v) / sizeof(v[0]); ++i)
        if (prefix_match(name, v[i])) return 1;
    return 0;
}

static const Root *resolve_root(const Config *c, const char *module) {
    const Root *best = NULL;
    size_t best_len = 0, i;
    for (i = 0; i < c->root_count; ++i) {
        size_t n = strlen(c->roots[i].prefix);
        if (n > best_len && prefix_match(module, c->roots[i].prefix)) {
            best = &c->roots[i]; best_len = n;
        }
    }
    return best;
}

static char *module_relpath(const char *module, const char *prefix) {
    size_t pn = strlen(prefix), tn, n, i;
    const char *tail;
    char *out;
    if (!strcmp(module, prefix)) {
        n = pn + 6;
        out = (char *)malloc(n);
        if (!out) return NULL;
        memcpy(out, prefix, pn);
        memcpy(out + pn, ".lean", 6);
        return out;
    }
    tail = module + pn + 1;
    tn = strlen(tail);
    n = pn + 1 + tn + 6;
    out = (char *)malloc(n);
    if (!out) return NULL;
    memcpy(out, prefix, pn);
    out[pn] = '/';
    for (i = 0; i < tn; ++i) out[pn + 1 + i] = tail[i] == '.' ? '/' : tail[i];
    memcpy(out + pn + 1 + tn, ".lean", 6);
    return out;
}

static char *module_output_relpath(const char *module) {
    size_t mn = strlen(module), n = mn + 6, i;
    char *out = (char *)malloc(n);
    if (!out) return NULL;
    for (i = 0; i < mn; ++i) out[i] = module[i] == '.' ? '/' : module[i];
    memcpy(out + mn, ".lean", 6);
    return out;
}

static int add_name(Name **a, size_t *count, size_t *cap, const char *name) {
    size_t i;
    for (i = 0; i < *count; ++i) if (!strcmp((*a)[i].name, name)) return 1;
    if (!grow((void **)a, cap, *count + 1, sizeof(Name))) return 0;
    (*a)[*count].name = dup_s(name);
    if (!(*a)[*count].name) return 0;
    ++*count; return 1;
}

static long find_module(const Run *r, const char *name) {
    size_t i;
    for (i = 0; i < r->module_count; ++i)
        if (!strcmp(r->modules[i].name, name)) return (long)i;
    return -1;
}

static int enqueue_module(Run *r, const char *name) {
    Module *m;
    if (!valid_module_name(name)) return 0;
    if (find_module(r, name) >= 0) return 1;
    if (!grow((void **)&r->modules, &r->module_cap, r->module_count + 1, sizeof(Module))) return 0;
    m = &r->modules[r->module_count++];
    m->name = dup_s(name); m->state = 0; m->source = NULL; m->destination = NULL;
    return m->name != NULL;
}

static char *replace_all(const char *input, const char *find, const char *replace, size_t *count) {
    const char *p = input, *hit;
    size_t fn = strlen(find), rn = strlen(replace), out_n = 0, hits = 0;
    char *out, *w;
    if (!fn) { if (count) *count = 0; return dup_s(input); }
    while ((hit = strstr(p, find)) != NULL) {
        out_n += (size_t)(hit - p) + rn;
        p = hit + fn; ++hits;
    }
    out_n += strlen(p);
    out = (char *)malloc(out_n + 1);
    if (!out) return NULL;
    p = input; w = out;
    while ((hit = strstr(p, find)) != NULL) {
        size_t n = (size_t)(hit - p);
        memcpy(w, p, n); w += n;
        memcpy(w, replace, rn); w += rn;
        p = hit + fn;
    }
    strcpy(w, p);
    if (count) *count = hits;
    return out;
}

static char *apply_edits(const Config *c, const char *module, const char *text, FILE *log) {
    char *current = dup_s(text);
    size_t i;
    if (!current) return NULL;
    for (i = 0; i < c->edit_count; ++i) {
        const EditRule *e = &c->edits[i];
        size_t count = 0;
        char *next;
        if (strcmp(e->scope, "*") && strcmp(e->scope, module)) continue;
        next = replace_all(current, e->find, e->replace, &count);
        if (!next) { free(current); return NULL; }
        fprintf(log, "%s\t%s\t%s\t%lu\n", module, e->find, e->replace, (unsigned long)count);
        free(current); current = next;
    }
    return current;
}

static char *mask_comments_strings(const char *src) {
    size_t n = strlen(src), i = 0;
    int block = 0, string = 0, escaped = 0;
    char *out = (char *)malloc(n + 1);
    if (!out) return NULL;
    while (i < n) {
        char c = src[i];
        if (block) {
            if (c == '/' && i + 1 < n && src[i + 1] == '-') {
                ++block; out[i] = out[i + 1] = ' '; i += 2; continue;
            }
            if (c == '-' && i + 1 < n && src[i + 1] == '/') {
                --block; out[i] = out[i + 1] = ' '; i += 2; continue;
            }
            out[i] = (c == '\n' || c == '\r') ? c : ' '; ++i; continue;
        }
        if (string) {
            out[i] = (c == '\n' || c == '\r') ? c : ' ';
            if (escaped) escaped = 0;
            else if (c == '\\') escaped = 1;
            else if (c == '"') string = 0;
            ++i; continue;
        }
        if (c == '/' && i + 1 < n && src[i + 1] == '-') {
            block = 1; out[i] = out[i + 1] = ' '; i += 2; continue;
        }
        if (c == '-' && i + 1 < n && src[i + 1] == '-') {
            while (i < n && src[i] != '\n') out[i++] = ' ';
            continue;
        }
        if (c == '"') { string = 1; out[i++] = ' '; continue; }
        out[i++] = c;
    }
    out[n] = '\0';
    return out;
}

static int ident_char(unsigned char c) {
    return isalnum(c) || c == '_' || c == '.' || c == '\'';
}

static int scan_imports(const char *text, Run *run) {
    char *masked = mask_comments_strings(text), *line;
    if (!masked) return 0;
    line = masked;
    while (line && *line) {
        char *next = strchr(line, '\n'), *p;
        if (next) *next = '\0';
        p = line;
        while (*p && isspace((unsigned char)*p)) ++p;
        if (!strncmp(p, "public", 6) && isspace((unsigned char)p[6])) {
            p += 6;
            while (*p && isspace((unsigned char)*p)) ++p;
        }
        if (!strncmp(p, "import", 6) && (!p[6] || isspace((unsigned char)p[6]))) {
            p += 6;
            while (*p) {
                char *start;
                size_t len;
                while (*p && isspace((unsigned char)*p)) ++p;
                if (!*p || !ident_char((unsigned char)*p)) break;
                start = p;
                while (*p && ident_char((unsigned char)*p)) ++p;
                len = (size_t)(p - start);
                if (len) {
                    char *name = (char *)malloc(len + 1);
                    int ok;
                    if (!name) { free(masked); return 0; }
                    memcpy(name, start, len); name[len] = '\0';
                    ok = enqueue_module(run, name);
                    free(name);
                    if (!ok) { free(masked); return 0; }
                }
            }
        }
        if (!next) break;
        line = next + 1;
    }
    free(masked);
    return 1;
}

static int copy_resources(const Config *c, const char *repo, const char *out) {
    size_t i;
    for (i = 0; i < c->copy_count; ++i) {
        char *src = join_path(repo, c->copies[i].source);
        char *dst = join_path(out, c->copies[i].destination);
        size_t n;
        char *data;
        if (!src || !dst) { free(src); free(dst); return 0; }
        data = read_file(src, &n);
        if (!data) {
            fprintf(stderr, "COPY source missing: %s\n", src);
            free(src); free(dst); return 0;
        }
        if (!write_file(dst, data, n)) {
            fprintf(stderr, "COPY failed: %s\n", dst);
            free(data); free(src); free(dst); return 0;
        }
        free(data); free(src); free(dst);
    }
    return 1;
}

static int write_metadata(const char *out, const Run *r) {
    char *p;
    FILE *f;
    size_t i;
    p = join_path(out, "closure.tsv");
    if (!p) return 0;
    f = fopen(p, "wb"); if (!f) { free(p); return 0; }
    fprintf(f, "module\tsource_path\tdestination_path\tstatus\n");
    for (i = 0; i < r->module_count; ++i) {
        if (r->modules[i].state == 2)
            fprintf(f, "%s\t%s\t%s\tCOPIED\n", r->modules[i].name,
                r->modules[i].source ? r->modules[i].source : "",
                r->modules[i].destination ? r->modules[i].destination : "");
    }
    fclose(f); free(p);

    p = join_path(out, "core-imports.tsv");
    if (!p) return 0;
    f = fopen(p, "wb"); if (!f) { free(p); return 0; }
    fprintf(f, "module\tstatus\n");
    for (i = 0; i < r->core_count; ++i) fprintf(f, "%s\tLEAN_TOOLCHAIN_PROVIDED\n", r->core[i].name);
    fclose(f); free(p);

    p = join_path(out, "unresolved-imports.tsv");
    if (!p) return 0;
    f = fopen(p, "wb"); if (!f) { free(p); return 0; }
    fprintf(f, "module\tstatus\n");
    for (i = 0; i < r->unresolved_count; ++i) fprintf(f, "%s\tUNRESOLVED\n", r->unresolved[i].name);
    fclose(f); free(p);

    p = join_path(out, "bundle-status.txt");
    if (!p) return 0;
    f = fopen(p, "wb"); if (!f) { free(p); return 0; }
    {
        size_t copied = 0;
        for (i = 0; i < r->module_count; ++i) if (r->modules[i].state == 2) ++copied;
        fprintf(f, "CLASSIFICATION=SOURCE_CLOSURE_HARVESTED_NOT_NATIVE\n");
        fprintf(f, "COPIED_MODULES=%lu\n", (unsigned long)copied);
    }
    fprintf(f, "QUEUED_MODULES=%lu\n", (unsigned long)r->module_count);
    fprintf(f, "LEAN_TOOLCHAIN_MODULES=%lu\n", (unsigned long)r->core_count);
    fprintf(f, "UNRESOLVED_MODULES=%lu\n", (unsigned long)r->unresolved_count);
    fprintf(f, "MATHLIB_INDEPENDENCE=NOT_ESTABLISHED_BY_COPYING\n");
    fclose(f); free(p);
    return 1;
}

static void free_config(Config *c) {
    size_t i;
    for (i=0;i<c->root_count;++i) { free(c->roots[i].prefix); free(c->roots[i].path); }
    for (i=0;i<c->entry_count;++i) free(c->entries[i].module);
    for (i=0;i<c->copy_count;++i) { free(c->copies[i].source); free(c->copies[i].destination); }
    for (i=0;i<c->edit_count;++i) { free(c->edits[i].scope); free(c->edits[i].find); free(c->edits[i].replace); }
    free(c->roots); free(c->entries); free(c->copies); free(c->edits);
}

static void free_run(Run *r) {
    size_t i;
    for (i=0;i<r->module_count;++i) { free(r->modules[i].name); free(r->modules[i].source); free(r->modules[i].destination); }
    for (i=0;i<r->core_count;++i) free(r->core[i].name);
    for (i=0;i<r->unresolved_count;++i) free(r->unresolved[i].name);
    free(r->modules); free(r->core); free(r->unresolved);
}

static int write_bundle_lakefile(const char *out, const Config *c) {
    char *path = join_path(out, "lakefile.toml");
    FILE *f;
    size_t i;
    if (!path) return 0;
    f = fopen(path, "wb");
    if (!f) { free(path); return 0; }
    fprintf(f, "name = \"Zeta7SourceClosure\"\nversion = \"0.1.0\"\ndefaultTargets = [\"SelfContainedZeta7\"]\nfixedToolchain = true\n\n");
    for (i = 0; i < c->root_count; ++i) {
        const char *p = c->roots[i].prefix;
        char *root_file = (char *)malloc(strlen(out) + strlen(p) + 7);
        int has_root;
        if (!root_file) { fclose(f); free(path); return 0; }
        sprintf(root_file, "%s/%s.lean", out, p);
        normalize(root_file);
        has_root = exists_path(root_file);
        free(root_file);
        fprintf(f, "[[lean_lib]]\nname = \"%s\"\n", p);
        if (has_root) fprintf(f, "roots = [\"%s\"]\n", p);
        else fprintf(f, "roots = []\n");
        fprintf(f, "globs = [\"%s.+\"]\n", p);
        if (!strcmp(p, "Mathlib")) {
            fprintf(f, "[lean_lib.leanOptions]\n");
            fprintf(f, "pp.unicode.fun = true\nautoImplicit = false\nmaxSynthPendingDepth = 3\n");
        }
        fprintf(f, "\n");
    }
    fclose(f); free(path);

    path = join_path(out, "lake-manifest.json");
    if (!path) return 0;
    f = fopen(path, "wb");
    if (!f) { free(path); return 0; }
    fprintf(f, "{\n  \"version\": \"1.2.0\",\n  \"packagesDir\": \".lake/packages\",\n  \"packages\": [],\n  \"name\": \"Zeta7SourceClosure\",\n  \"lakeDir\": \".lake\",\n  \"fixedToolchain\": true\n}\n");
    fclose(f); free(path);
    return 1;
}

static void usage(const char *exe) {
    fprintf(stderr, "Usage: %s --repo <repo-root> --map <map.tsv> --out <new-output-dir>\n", exe);
    fprintf(stderr, "Output must not already exist. Source files are never modified.\n");
}

int main(int argc, char **argv) {
    const char *repo_arg = NULL, *map_arg = NULL, *out_arg = NULL;
    char *repo = NULL, *map_path = NULL, *out = NULL, *edit_path = NULL;
    Config config = {0};
    Run run = {0};
    FILE *edit_log = NULL;
    size_t i, cursor;
    int code = 1;

    for (i = 1; i < (size_t)argc; ++i) {
        if (!strcmp(argv[i], "--repo") && i + 1 < (size_t)argc) repo_arg = argv[++i];
        else if (!strcmp(argv[i], "--map") && i + 1 < (size_t)argc) map_arg = argv[++i];
        else if (!strcmp(argv[i], "--out") && i + 1 < (size_t)argc) out_arg = argv[++i];
        else { usage(argv[0]); goto done; }
    }
    if (!repo_arg || !map_arg || !out_arg) { usage(argv[0]); goto done; }
    repo = dup_s(repo_arg);
    map_path = join_path(repo_arg, map_arg);
    out = join_path(repo_arg, out_arg);
    if (!repo || !map_path || !out) goto done;
    normalize(repo); normalize(map_path); normalize(out);
    if (!is_dir(repo)) { fprintf(stderr, "Repository root missing: %s\n", repo); goto done; }
    if (!safe_relative(map_arg) || !safe_relative(out_arg)) { fprintf(stderr, "Map and output paths must be safe repository-relative paths.\n"); goto done; }
    if (exists_path(out)) { fprintf(stderr, "Refusing to overwrite: %s\n", out); goto done; }
    if (!load_map(map_path, &config)) goto done;

    /* Create the requested output directory without deleting or replacing anything. */
    {
        char *probe = join_path(out, "placeholder.tmp");
        int dirs_ok;
        if (!probe) goto done;
        dirs_ok = mkdirs_for_file(probe);
        free(probe);
        if (!dirs_ok) goto done;
    }
    if (z7_mkdir(out) != 0 && errno != EEXIST) {
        fprintf(stderr, "Cannot create output directory: %s\n", out); goto done;
    }
    edit_path = join_path(out, "edits.tsv");
    if (!edit_path) goto done;
    edit_log = fopen(edit_path, "wb");
    if (!edit_log) goto done;
    fprintf(edit_log, "module\tfind\treplace\toccurrences\n");

    for (i = 0; i < config.entry_count; ++i)
        if (!enqueue_module(&run, config.entries[i].module)) goto done;

    for (cursor = 0; cursor < run.module_count; ++cursor) {
        const char *module = run.modules[cursor].name;
        const Root *root;
        char *rel = NULL, *dst_rel = NULL, *root_path = NULL;
        char *src_path = NULL, *dst_path = NULL, *raw = NULL, *edited = NULL;
        size_t raw_n = 0;
        if (run.modules[cursor].state == 2 || run.modules[cursor].state == 3 || run.modules[cursor].state == 4) continue;
        run.modules[cursor].state = 1;

        if (is_core_module(module)) {
            if (!add_name(&run.core, &run.core_count, &run.core_cap, module)) goto done;
            run.modules[cursor].state = 3;
            continue;
        }
        root = resolve_root(&config, module);
        if (!root) {
            if (!add_name(&run.unresolved, &run.unresolved_count, &run.unresolved_cap, module)) goto done;
            fprintf(stderr, "Unmapped import: %s\n", module);
            run.modules[cursor].state = 4;
            continue;
        }
        rel = module_relpath(module, root->prefix);
        dst_rel = module_output_relpath(module);
        root_path = join_path(repo, root->path);
        if (!rel || !dst_rel || !root_path) goto module_fail;
        src_path = join_path(root_path, rel);
        dst_path = join_path(out, dst_rel);
        if (!src_path || !dst_path) goto module_fail;
        raw = read_file(src_path, &raw_n);
        if (!raw) {
            fprintf(stderr, "Missing source for %s: %s\n", module, src_path);
            if (!add_name(&run.unresolved, &run.unresolved_count, &run.unresolved_cap, module)) goto module_fail;
            run.modules[cursor].state = 4;
            goto module_cleanup;
        }
        edited = apply_edits(&config, module, raw, edit_log);
        if (!edited) goto module_fail;
        if (!write_file(dst_path, edited, strlen(edited))) {
            fprintf(stderr, "Cannot write destination: %s\n", dst_path); goto module_fail;
        }
        /* Print before scan_imports because it may realloc the module queue. */
        printf("COPIED %s\n", module);
        /* scan_imports may realloc run.modules; never retain a Module pointer across it. */
        {
            char *source_record = join_path(root->path, rel);
            char *destination_record = dup_s(dst_rel);
            if (!source_record || !destination_record) {
                free(source_record); free(destination_record); goto module_fail;
            }
            if (!scan_imports(edited, &run)) {
                free(source_record); free(destination_record); goto module_fail;
            }
            run.modules[cursor].source = source_record;
            run.modules[cursor].destination = destination_record;
            run.modules[cursor].state = 2;
        }
        goto module_cleanup;

module_fail:
        free(rel); free(dst_rel); free(root_path); free(src_path); free(dst_path);
        free(raw); free(edited);
        goto done;
module_cleanup:
        free(rel); free(dst_rel); free(root_path); free(src_path); free(dst_path);
        free(raw); free(edited);
    }

    if (fclose(edit_log) != 0) { edit_log = NULL; goto done; }
    edit_log = NULL;
    if (!copy_resources(&config, repo, out)) goto done;
    if (!write_metadata(out, &run)) goto done;
    if (run.unresolved_count) {
        fprintf(stderr, "Closure incomplete: %lu unresolved modules; see unresolved-imports.tsv\n",
                (unsigned long)run.unresolved_count);
        goto done;
    }
    if (!write_bundle_lakefile(out, &config)) goto done;
    {
        size_t copied = 0;
        for (i = 0; i < run.module_count; ++i) if (run.modules[i].state == 2) ++copied;
        printf("SOURCE_CLOSURE_COMPLETE: %lu source modules copied; %lu core modules supplied by Lean toolchain.\n",
               (unsigned long)copied, (unsigned long)run.core_count);
    }
    printf("CLASSIFICATION: SOURCE_CLOSURE_HARVESTED_NOT_NATIVE\n");
    code = 0;

done:
    if (edit_log) fclose(edit_log);
    free_config(&config); free_run(&run);
    free(repo); free(map_path); free(out); free(edit_path);
    return code;
}
