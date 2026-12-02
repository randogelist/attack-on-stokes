"""Read the local Lean endpoint register and render its B-Tier chains."""
import argparse
from collections import defaultdict
import json
import os
from pathlib import Path, PurePosixPath
import re
import tempfile
from urllib.parse import quote


SECTION = "## Local Lean endpoint chain"
BEGIN = "<!-- begin: local Lean endpoint chain -->"
END = "<!-- end: local Lean endpoint chain -->"
MARKERS = re.compile(r"^(?:" + "|".join(map(re.escape, (SECTION, BEGIN, END))) + r")(?=\r?$)", re.MULTILINE)
NON_SOURCE_DIRS = {"CompilePackets", "MethbokeFull", "MethbokeHistorical", "MethbokeBranches", "NavierStokesAndEulerFull"}
STEP = re.compile(r"^### S([1-9][0-9]*)\r?$", re.MULTILINE)
STEP_LINK = re.compile(r"\[S(\d+)\]\(#s(\d+)\)")


def text_field(record, field):
    value = record.get(field)
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"missing endpoint register field {field}")
    return value


def lean_path(record, field):
    raw = text_field(record, field)
    path = PurePosixPath(raw)
    if (str(path) != raw or path.parts[:1] != ("LeanCutout",) or ".." in path.parts
            or path.suffix != ".lean" or any(c in raw for c in "\\:#?\r\n")):
        raise ValueError(f"invalid Lean cutout {field}: {raw!r}")
    return path


def validate_sources(register):
    revision = text_field(register, "source_snapshot")
    if not re.fullmatch(r"[a-f0-9]{40}", revision):
        raise ValueError("the cutout register requires an exact source revision")
    if register.get("schema") != "ggh-subspine-cutout-endpoints-v1":
        raise ValueError("unsupported cutout endpoint register")
    for key, source in register["endpoints"].items():
        path = lean_path(source, "path")
        name = text_field(source, "declaration")
        if path.parts[1] in NON_SOURCE_DIRS or "Mathlib" in path.parts[1:-1]:
            raise ValueError(f"{key}: expected a tracked Lean cutout source path")
        selector = source.get("selector")
        if selector is not None:
            if (not isinstance(selector, dict)
                    or not re.fullmatch(r"[A-Za-z0-9._-]+", text_field(selector, "id"))
                    or lean_path(selector, "wrapper").parts[:2] != ("LeanCutout", "CompilePackets")):
                raise ValueError(f"{key}: invalid compile-packet selector")
        if type(source.get("line")) is not int or source["line"] < 1:
            raise ValueError(f"{key}: invalid endpoint line")
        if key != str(path) + "#" + name:
            raise ValueError(f"{key}: endpoint key differs from source location")
        text_field(source, "kind")
    return "https://github.com/randogelist/attack-on-stokes/blob/" + revision + "/"


def source_anchor(base_url, source):
    return dict(path=source["path"], line=source["line"], declaration=source["declaration"],
                attachment="local_cutout", required_cutout=True, url=base_url + source["path"] + "#L" + str(source["line"]))


def formalization_plan(key, bridge, catalog, original):
    """Map the authored dossier to source declarations and local step dependencies."""
    component = re.sub(r"[.-]", "_", key)
    namespace = "AttackOnStokes.Bridges." + component
    inputs = {}
    for alias, item in bridge["bindings"].items():
        source = catalog[item["endpoint"]]
        inputs[alias] = dict(source, provides=item["provides"])

    headings = list(STEP.finditer(original))
    steps = bridge["steps"]
    if not steps or [int(m[1]) for m in headings] != list(range(1, len(steps) + 1)):
        raise ValueError(f"{key}: cutout chain and numbered subspine disagree")
    obligations = []
    for idx, heading in enumerate(headings):
        number = idx + 1
        end = headings[idx + 1].start() if number < len(headings) else len(original)
        body = original[heading.end():end].strip()
        statement = body.split("\n", 1)[0].strip()
        if statement.startswith("**") and statement.endswith("**"):
            statement = statement[2:-2].strip()
        dependencies = []
        for line in body.splitlines():
            if line.startswith("Uses [S"):
                refs = STEP_LINK.findall(line)
                if len(refs) != line.count("[S"):
                    raise ValueError(f"{key}.S{number}: malformed step link: {line}")
                for label, anchor in refs:
                    if label != anchor or not 1 <= int(label) < number or "S" + label in dependencies:
                        raise ValueError(f"{key}.S{number}: invalid local prerequisite: {line}")
                    dependencies.append("S" + label)
        obligations.append(dict(id=f"S{number}", proposed_lemma=f"step{number}",
                                statement=statement or text_field(steps[idx], "inference"), uses_steps=dependencies,
                                uses_cutouts=steps[idx]["uses"]))
    return dict(proposed_module="Spine.Bridges." + component, proposed_namespace=namespace,
                proposed_endpoint=namespace + ".conclusion", source_file=f"LeanCutout/CompilePackets/Spine/BridgeSources/Spine/Bridges/{component}.lean",
                inputs=inputs, steps=obligations)


def render_chain(key, bridge, catalog, base_url, handoff):
    steps = bridge["steps"]
    bindings = bridge["bindings"]
    lines = [SECTION, ""]
    names, anchors = {}, []
    for alias, item in bindings.items():
        source = catalog[item["endpoint"]]
        anchor = source_anchor(base_url, source)
        anchors.append(anchor)
        name = source.get("qualified_name", source["declaration"])
        names[alias] = name
        link = f"[`{name}`]({anchor['url']})"
        if source.get("selector"):
            selector = source["selector"]
            link += f" · [selector {selector['id']}]({base_url}{selector['wrapper']})"
        scope = text_field(item, "provides")
        lines.append(f"- {link} ({source['kind']}). {scope}")
    if not bindings:
        lines.append("This chain starts directly from its stated mathematical inputs. An exact cutout endpoint is still unregistered here.")
    lines.append("")
    used = set()
    for number, step in enumerate(steps, 1):
        uses = step["uses"]
        if (type(step["n"]) is not int or step["n"] != number or not isinstance(uses, list)
                or len(set(uses)) != len(uses) or not set(uses) <= names.keys()):
            raise ValueError(f"{key}.S{number}: invalid cutout references")
        used.update(uses)
        detail = text_field(step, "inference")
        citations = ", ".join("`" + names[alias] + "`" for alias in uses)
        introduction = f" *Cutout input:* {citations}." if uses else " *B-Tier deduction.*"
        lines.extend([f"{number}. [S{number}](#s{number}).{introduction} {detail}", ""])
    if used != set(bindings):
        raise ValueError(f"{key}: cutout endpoint has no corresponding step")
    lines.extend(["**Target identity.** " + text_field(bridge, "identity"), "",
                  "**Closure.** " + text_field(bridge, "closure")])
    lines.extend(["", "### Lean formalization plan", "",
                  f"[Lean source for `{handoff['proposed_module']}`](../../{handoff['source_file']}) · "
                  f"conclusion `{handoff['proposed_endpoint']}`.", "",
                  "| Lean proposition | Mathematical obligation | Uses earlier steps |",
                  "| --- | --- | --- |"])
    for step in handoff["steps"]:
        sid = step["id"]
        refs = ", ".join(f"[{dep}](#{dep.lower()})" for dep in step["uses_steps"]) or "—"
        claim = step["statement"].replace("|", "\\|")
        lines.append(f"| `{step['proposed_lemma']}` | [{sid}](#{sid.lower()}) {claim} | {refs} |")
    return "\n".join(lines), anchors


def register_counts(catalog, bridges):
    steps = [step for bridge in bridges.values() for step in bridge["steps"]]
    with_input = sum(bool(step["uses"]) for step in steps)
    return {
        "bridges": len(bridges),
        "steps": len(steps),
        "steps_with_cutout_input": with_input,
        "steps_from_bridge_inputs": len(steps) - with_input,
        "bridge_bindings": sum(len(bridge["bindings"]) for bridge in bridges.values()),
        "unique_endpoints": len(catalog),
        "source_files": len({source["path"] for source in catalog.values()}),
        "endpoints_with_packet_selector": sum(source.get("selector") is not None for source in catalog.values()),
    }


def render_index(catalog, bridges, order, counts, base_url, index_path, register_path, directory):
    def relative(path):
        return quote(Path(os.path.relpath(path, index_path.parent)).as_posix())

    uses = defaultdict(list)
    for key in order:
        bridge = bridges[key]
        bindings = bridge["bindings"]
        dossier = relative(directory / (key + ".md"))
        for step in bridge["steps"]:
            number = step["n"]
            for endpoint in dict.fromkeys(bindings[alias]["endpoint"] for alias in step["uses"]):
                uses[endpoint].append(f"[{key}.S{number}]({dossier}#s{number})")

    lines = ["# Lean cutout endpoints for the bridge subspines", "",
             f"The {counts['bridges']} bridge dossiers contain {counts['steps']} numbered B-Tier deductions. "
             f"{counts['steps_with_cutout_input']} steps use at least one declaration directly from a tracked Lean cutout. "
             f"The other {counts['steps_from_bridge_inputs']} follow from stated bridge inputs or need the analytic argument identified in the dossier. "
             "A citation can supply a special case, definition or algebraic identity. Each dossier specifies what that citation contributes to the target.", "",
             f"There are **{counts['unique_endpoints']} distinct declarations in {counts['source_files']} source files**, with {counts['bridge_bindings']} bridge-level bindings. "
             f"{counts['endpoints_with_packet_selector']} declarations also match an existing packet selector by source path, line and name. "
             "The source links resolve to the inspected revision. All verification reported here is static.", "",
             f"[Bridge dossiers and paper status]({relative(directory / 'README.md')}) · "
             f"[Machine-readable register]({relative(register_path)}) · "
             f"[Preparing and checking packets]({relative(Path(__file__).with_name('README.md'))})", ""]
    if "CH01" in bridges and "D3-QFB" in bridges:
        lines.extend(["## Reading a chain", "",
                      f"In [CH01]({relative(directory / 'CH01.md')}#local-lean-endpoint-chain) the periodic SmallH12 declarations supply the physical solution and its estimates. "
                      "The graph identity, strict chart estimate and quantifier over finite horizons appear as separate deductions. "
                      f"In [D3-QFB]({relative(directory / 'D3-QFB.md')}#local-lean-endpoint-chain) the tail theorem has periodic three-dimensional scope. "
                      "Gluing requires overlap with a regular prefix, and the extension still needs a tail theorem on the target domain.", ""])
    lines.extend(["## Declarations by source project", "",
                  "The rightmost column links to every numbered deduction using the declaration. Different declarations of the same name are distinguished by file, source line and revision.", ""])
    families = defaultdict(list)
    for endpoint, source in catalog.items():
        parts = PurePosixPath(source["path"]).parts
        family = "/".join(parts[1:3]) if parts[1] == "Library" else parts[1]
        families[family].append(endpoint)
    for family, members in sorted(families.items()):
        lines.extend(["### " + family, "", "| Declaration and source line | Packet selector | Bridge steps |", "| --- | --- | --- |"])
        for endpoint in sorted(members, key=lambda member: (catalog[member]["declaration"].casefold(), member)):
            source = catalog[endpoint]
            name = source.get("qualified_name", source["declaration"])
            link = f"[`{name}`]({base_url}{quote(source['path'])}#L{source['line']})"
            selector = source.get("selector")
            packet = f"[{selector['id']}]({base_url}{quote(selector['wrapper'])})" if selector else "—"
            lines.append(f"| {link} | {packet} | {', '.join(uses[endpoint])} |")
        lines.append("")
    return "\n".join(lines) + "\n"


def register_subspines(register, rows, directory, write=False, *, index_path=None, register_path=None):
    base_url = validate_sources(register)
    catalog, bridges = register["endpoints"], register["bridges"]
    if set(bridges) != set(rows):
        raise ValueError("cutout register must cover exactly the scheduled subbridges")
    referenced = {b["endpoint"] for bridge in bridges.values() for b in bridge["bindings"].values()}
    if referenced != set(catalog):
        raise ValueError("cutout endpoint catalog and bridge uses differ")
    updates = []
    modules = {}
    for key, row in rows.items():
        file = directory / (key + ".md")
        document = file.read_bytes().decode("utf-8")
        marks = list(MARKERS.finditer(document))
        newline = "\r\n" if "\r\n" in document else "\n"
        if not marks:
            prefix = document + ("" if document.endswith(newline * 2) else
                                 newline if document.endswith(newline) else newline * 2)
            suffix = newline
        elif [match.group() for match in marks] == [BEGIN, SECTION, END]:
            prefix, suffix = document[:marks[0].start()], document[marks[-1].end():]
        else:
            raise ValueError(f"{key}: ambiguous local endpoint section; expected one bounded block")
        handoff = formalization_plan(key, bridges[key], catalog, prefix + suffix)
        module = handoff["proposed_module"]
        if module.casefold() in modules:
            raise ValueError(f"{key} and {modules[module.casefold()]} have overlapping module paths: {module}")
        modules[module.casefold()] = key
        handoff["cutout_source_revision"] = register["source_snapshot"]
        row["lean_handoff"] = handoff
        section, anchors = render_chain(key, bridges[key], catalog, base_url, handoff)
        if [m.group() for m in MARKERS.finditer(section)] != [SECTION]:
            raise ValueError(f"{key}: endpoint text contains a reserved section marker")
        block = "\n".join((BEGIN, section, END)).replace("\n", newline)
        combined = prefix + block + suffix
        if document != combined:
            if not write:
                raise ValueError(f"{key}: refresh the dossier with cutout_endpoints.py --write")
            updates.append((file, combined))
        row["cutout_endpoint_chain"] = bridges[key]
        required = {(a["path"], a["line"], a["declaration"]): a for a in anchors}
        merged = []
        for existing in row["anchors"]:
            identity = (existing["path"], existing["line"], existing["declaration"])
            merged.append(dict(existing, **required.pop(identity, {})))
        row["anchors"] = merged + list(required.values())
    if "summary" in register or index_path is not None:
        counts = register_counts(catalog, bridges)
        if "summary" in register:
            summary = register["summary"]
            if not isinstance(summary, dict):
                raise ValueError("cutout register summary mismatch: expected a count dictionary")
            for name, count in counts.items():
                value = summary.get(name)
                if type(value) is not int or value != count:
                    raise ValueError(f"cutout register summary mismatch for {name}: expected {count}, found {value!r}")
    if index_path is not None:
        if index_path.suffix != ".md" or index_path.resolve() in {(directory / (key + ".md")).resolve() for key in rows}:
            raise ValueError(f"{index_path}: expected a separate Markdown index")
        index = render_index(catalog, bridges, rows, counts, base_url, index_path, register_path, directory)
        if not index_path.exists() or index_path.read_bytes() != index.encode("utf-8"):
            if not write:
                raise ValueError(f"{index_path}: refresh the index with cutout_endpoints.py --write")
            updates.append((index_path, index))
    # No output is touched until all bridges and the requested index have validated.
    for file, combined in updates:
        tmp = None
        try:
            with tempfile.NamedTemporaryFile(dir=file.parent, delete=False) as stream:
                tmp = Path(stream.name)
                stream.write(combined.encode("utf-8"))
            tmp.chmod(file.stat().st_mode if file.exists() else 0o644)
            tmp.replace(file)
        finally:
            if tmp is not None and tmp.exists():
                tmp.unlink()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="refresh the local dossier sections and registered reverse index")
    args = parser.parse_args()
    workflow = Path(__file__).resolve().parent
    plan = json.loads((workflow / "plan.json").read_text(encoding="utf-8"))
    register_path = workflow.parent / plan["cutout_endpoint_register"]
    register = json.loads(register_path.read_text(encoding="utf-8"))
    rows = {key: {"anchors": []} for stage in plan["stages"] for key in stage["jobs"]}
    index_path = workflow.parent / plan["cutout_endpoint_index"] if "cutout_endpoint_index" in plan else None
    register_subspines(register, rows, workflow.parent / plan["subspine_directory"], args.write,
                       index_path=index_path, register_path=register_path)


if __name__ == "__main__":
    main()
