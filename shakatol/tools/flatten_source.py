#!/usr/bin/env python3
"""Flatten the project sources for Shakatol.SHAKATOL, leaving Mathlib external.

Run on the shakatol package from the revision identified in HEADER to reproduce
the recorded snapshot. The command reads the package on disk and does not
perform a build or verify a revision; provenance below refers to the original.
"""

import argparse
from pathlib import Path
import re
import sys


HEADER = """/-
SHAKATOL — flattened project source

Target declaration: Shakatol.SHAKATOL
Repository: randogelist/attack-on-stokes
Tested original source revision: e3c733dd34e380585c8008f0cef9b96dbc36b152
Package: shakatol
Toolchain: leanprover/lean4:v4.33.0
Mathlib revision: db584cd6d46c92f209a44c0f1c829460d327499d

Project modules appear in dependency order. Their imports are consolidated
at the top. Each original module body is enclosed in its own unnamed
section to preserve file-local options, openings and notation. The public
declaration names are retained. The private declaration is local to this
flattened module, which gives it a new internal kernel name.

The original source modules passed their native work check. This flattened
representation has only been checked against source. Mathlib and Lean
remain external dependencies.

Vendored external-pi author notices and original license are retained.
Vendored source: randogelist/zetahyperbolic-axiom at
b56c8102d25b931a601992c93bf30b19cc7ee103.
-/
"""
MODULE_IMPORT = re.compile(r"import[ \t]+([A-Za-z_]\w*(?:\.[A-Za-z_]\w*)*)[ \t]*")


def split_imports(source):
    """Split this package's single-module imports out of the Lean header."""
    imports, body = [], []
    depth = 0
    header = True
    for line in source.splitlines(keepends=True):
        omit = False
        if header:
            i = 0
            while i < len(line):
                if line.startswith("/-", i):
                    depth += 1
                    i += 2
                elif depth and line.startswith("-/", i):
                    depth -= 1
                    i += 2
                elif depth or line[i].isspace():
                    i += 1
                elif line.startswith("--", i):
                    break
                else:
                    command = line[i:].rstrip("\r\n")
                    match = MODULE_IMPORT.fullmatch(command)
                    if match and not line[:i].strip():
                        imports.append(match.group(1))
                        omit = True
                        break
                    if re.match(r"(?:(?:public|private|meta)\s+)*import\b", command):
                        raise ValueError(f"unsupported import form: {command}")
                    if re.match(r"(?:module|prelude)\b", command):
                        raise ValueError(f"unsupported module header: {command}")
                    header = False
                    break
        if not omit:
            body.append(line)
    return imports, "".join(body)


def flatten(package):
    license_path = package / "LeanPaper/ExternalPi/LICENSE"
    license_text = license_path.read_bytes().decode("utf-8").rstrip("\r\n")
    if "/-" in license_text or "-/" in license_text:
        raise ValueError("the license cannot be embedded in a Lean block comment")
    sections, external, visited, stack = [], {}, set(), []
    inputs = {license_path.resolve()}

    def visit(module):
        if module in visited:
            return
        if module in stack:
            raise ValueError("local import cycle: " + " -> ".join(stack + [module]))
        relative = Path(*module.split(".")).with_suffix(".lean")
        path = package / relative
        inputs.add(path.resolve())
        imports, body = split_imports(path.read_bytes().decode("utf-8"))
        stack.append(module)
        for dependency in imports:
            if dependency == "Mathlib" or dependency.startswith("Mathlib."):
                external[dependency] = None
            else:
                visit(dependency)
        stack.pop()
        visited.add(module)
        name = relative.as_posix()
        if not body.endswith("\n"):
            body += "\n"
        sections.append(f"-- BEGIN SOURCE {name}\nsection\n{body}end\n-- END SOURCE {name}")

    visit("Shakatol")
    imports = "\n".join(f"import {name}" for name in external)
    license_block = f"\n/-\nOriginal shakatol/LeanPaper/ExternalPi/LICENSE\n\n{license_text}\n-/"
    return "\n\n".join([HEADER, imports, license_block, *sections]) + "\n", inputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, default=Path(__file__).resolve().parents[1],
                        help="shakatol package directory (defaults to the tool's parent package)")
    parser.add_argument("-o", "--output", type=Path, help="output file (defaults to stdout)")
    args = parser.parse_args()
    try:
        result, inputs = flatten(args.package)
        if args.output is None:
            sys.stdout.buffer.write(result.encode("utf-8"))
        elif args.output.resolve() in inputs:
            raise ValueError("refusing to overwrite an input with the flattened source")
        else:
            args.output.write_bytes(result.encode("utf-8"))
    except (OSError, ValueError) as error:
        parser.exit(1, f"SAFE_STOP: {error}\n")


if __name__ == "__main__":
    main()
