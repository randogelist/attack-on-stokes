"""Static declaration-level donor suggestions, never elaborated dependency evidence."""
import re
from copy_lean_closure import tokens, imports, IDENT, BUILTINS, module_file

ID = re.compile(IDENT)
DECLARATIONS = {"theorem", "lemma", "def", "abbrev", "opaque", "structure", "inductive", "class"}
FLAGGED = {"axiom", "sorry", "sorryAx", "admit", "unsafe", "implemented_by", "extern"}
CONCEPTS = set(("polynomial coeff coefficient eval evaluation denominator numerator lattice "
                "floor fraction rational rat integer cast lcm gcd log exp decay cofinal geometric "
                "bound budget normalization moment determinant bernoulli matrix harmonic zeta "
                "irrational recovery positive power").split())


def words(name):
    name = re.sub(r"([a-z0-9])([A-Z])", r"\1_\2", name)
    return set(re.findall(r"[a-z]+", name.lower())) & CONCEPTS


def inspect(data):
    source = data.decode("utf-8-sig")
    stream = list(tokens(source))
    declarations = []
    for i, kind in enumerate(stream[:-1]):
        if kind not in DECLARATIONS:
            continue
        j = i + 1
        if not ID.fullmatch(stream[j]):
            continue
        name = stream[j]
        while j+2 < len(stream) and stream[j+1] == "." and ID.fullmatch(stream[j+2]):
            name += "." + stream[j+2]
            j += 2
        declarations.append((kind, name, i > 0 and stream[i-1] == "private"))
    return {"imports": imports(source), "decls": declarations,
            "identifiers": {x for x in stream if ID.fullmatch(x)},
            "flags": sorted(set(stream) & FLAGGED)}


def kernel_core_candidate(src, path, active=None, memo=None):
    """Check transitive imports in the explicitly registered native kernel."""
    if not path.startswith("native-kernel/") or not path.endswith(".lean"):
        return False
    active = set() if active is None else active
    memo = {} if memo is None else memo
    if path in active:
        return False
    if path in memo:
        return memo[path]
    active.add(path)
    try:
        info = inspect(src.read(path))
        ok = not info["flags"]
        for dep in info["imports"]:
            if dep.split(".")[0] in BUILTINS:
                continue
            if dep != "Zeta7Native" and not dep.startswith("Zeta7Native."):
                ok = False
                break
            child = "native-kernel/" + module_file(dep)
            if not src.contains(child) or not kernel_core_candidate(src, child, active, memo):
                ok = False
                break
        memo[path] = ok
        return ok
    finally:
        active.remove(path)


def discover(src, project, report, roots, limit=12):
    if not 1 <= limit <= 100:
        raise ValueError("donor suggestion limit must be in 1..100")
    if not roots or any(not r.endswith("/") or r.startswith("/") or ".." in r.split("/")
                        or "\\" in r or ":" in r for r in roots):
        raise ValueError("invalid donor search roots")
    donors, skipped, memo = {}, {}, {}
    for path in sorted(src.files):
        if not path.endswith(".lean") or not any(path.startswith(r) for r in roots):
            continue
        try:
            data = src.read(path)
            info = inspect(data)
            if "WorkCheck" in path or info["flags"]:
                skipped[path] = "CHECK_MODULE_OR_FLAGGED_SOURCE:" + ",".join(info["flags"])
                continue
            info["core_only_transitive_candidate"] = kernel_core_candidate(src, path, memo=memo)
            info["data"] = data
            donors[path] = info
        except (OSError, ValueError, UnicodeError) as error:
            skipped[path] = str(error)

    result, duplicate_copies = {}, {}
    for task in report["replacement_worklist"]:
        module, path = task["module"], task["source"]
        source = project.sources.read(path)
        target = inspect(source)
        target_terms = words(module)
        for _, name, _ in target["decls"]:
            target_terms.update(words(name))
        for dep in task["external_imports"]:
            target_terms.update(words(dep))
        matches, duplicates = [], []
        for donor_path, info in donors.items():
            if info["data"] == source:
                duplicates.append(donor_path)
                continue
            for kind, name, private in info["decls"]:
                base = name.rsplit(".", 1)[-1]
                overlap = sorted(words(name) & target_terms)
                exact = len(base) >= 5 and base in target["identifiers"]
                if not exact and len(overlap) < 2:
                    continue
                score = (20 if exact else 0) + 3*len(overlap)
                if info["core_only_transitive_candidate"]:
                    score += 12
                if private:
                    score -= 4
                matches.append({"path": donor_path, "declaration": name, "kind": kind,
                                "private": private, "exact_identifier_match": exact,
                                "shared_concepts": overlap, "score": score,
                                "direct_imports": info["imports"],
                                "core_only_transitive_candidate": info["core_only_transitive_candidate"],
                                "status": "UNVERIFIED_LEXICAL_SUGGESTION"})
        matches.sort(key=lambda r: (-r["score"], r["path"], r["declaration"]))
        result[module] = matches[:limit]
        duplicate_copies[module] = duplicates
    return {"classification": "LEXICAL_INDEX_ONLY_NOT_PROOF_DEPENDENCY_EVIDENCE",
            "source_commit": src.revision, "search_roots": roots,
            "indexed_files": len(donors), "indexed_declaration_heads": sum(len(x["decls"]) for x in donors.values()),
            "skipped_files": skipped, "byte_identical_copies_excluded": duplicate_copies,
            "suggestions": result}
