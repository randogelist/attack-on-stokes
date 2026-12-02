#!/usr/bin/env python3
"""Check the recorded Lean source imports, root closures and pinned foundation references offline."""

import json
from functools import lru_cache
from pathlib import Path, PurePosixPath
import re
import sys


ROOT = Path(__file__).resolve().parents[2]
CUTOUT = 'LeanCutout'
MODULE = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
IMPORT = re.compile(rf'(?:(?:public|meta)\s+)*import\s+({MODULE})')
IMPORT_START = re.compile(r'^(?:(?:private|public|protected|meta|noncomputable)\s+)*import\b')


def require(condition, message):
    if not condition:
        raise ValueError(message)


def header_lines(source):
    """Strip header whitespace and comments, including nested Lean block comments."""
    depth = 0
    for number, line in enumerate(source.removeprefix('\ufeff').splitlines(), 1):
        i = 0
        code = []
        while i < len(line):
            if line.startswith('/-', i):
                depth += 1
                i += 2
                code.append(' ')
            elif depth:
                if line.startswith('-/', i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            elif line.startswith('--', i):
                break
            else:
                code.append(line[i])
                i += 1
        text = ''.join(code).strip()
        if text:
            yield number, text
    require(depth == 0, 'unclosed block comment in source header')


def read_header(source):
    """Return explicit imports in source order and whether this file requests prelude."""
    imports = []
    prelude = False
    module = False
    for number, line in header_lines(source):
        if line == 'module' and not module and not imports and not prelude:
            module = True
        elif line == 'prelude' and not prelude and not imports:
            prelude = True
        elif match := IMPORT.fullmatch(line):
            name = match[1]
            require(name not in ('all', 'import'), f'unsupported import at line {number}: {line}')
            imports.append(name)
        elif (IMPORT_START.match(line) or re.match(r'^(?:module|prelude)\b', line)
              or line in {'public', 'private', 'meta', 'protected'}):
            raise ValueError(f'unsupported header at line {number}: {line}')
        else:
            break
    return imports, prelude


def unique_fields(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, f'duplicate JSON key {key!r}')
        result[key] = value
    return result


def read_json(path):
    return json.loads(path.read_text(encoding='utf-8'), object_pairs_hook=unique_fields)


def relative_path(value):
    require(isinstance(value, str) and value and '\\' not in value, f'invalid relative path {value!r}')
    path = PurePosixPath(value)
    require(not path.is_absolute() and '..' not in path.parts and path.as_posix() == value,
            f'noncanonical relative path {value!r}')
    return path


def repo_path(root, value):
    path = (root / relative_path(value)).resolve()
    require(path.is_relative_to(root), f'path escapes repository: {value}')
    return path


@lru_cache(maxsize=None)
def file_header(path):
    try:
        return read_header(path.read_text(encoding='utf-8-sig'))
    except (ValueError, UnicodeError) as error:
        raise ValueError(f'{path}: {error}') from error


def foundation_modules(version, foundation):
    modules = foundation['modules']
    require('Init' in modules, f'missing implicit Init source for {version}')
    for name, origin in modules.items():
        require(re.fullmatch(MODULE, name), f'{version}: invalid foundation module {name!r}')
        namespace = name.split('.')[0]
        if namespace == 'Mathlib':
            provider = foundation['mathlib']
            repository = 'leanprover-community/mathlib4'
            prefix = ''
        elif namespace in ('Init', 'Lean', 'Std', 'Lake'):
            provider = foundation['lean']
            repository = 'leanprover/lean4'
            prefix = 'src/lake/' if namespace == 'Lake' else 'src/'
        else:
            raise ValueError(f'{version}: no checked foundation source root for {name}')
        require(origin['repository'] == provider['repository'] == repository and
                origin['revision'] == provider['revision'] and re.fullmatch(r'[0-9a-f]{40}', origin['revision']),
                f'{version}: provider or revision differs for {name}')
        expected = prefix + name.replace('.', '/') + '.lean'
        require(str(relative_path(origin['path'])) == expected, f'{version}: expected {expected} for {name}')
    return modules


def check_view(label, nodes, roots, overrides, foundation):
    for raw, provider in overrides.items():
        require(raw in nodes and provider in nodes and provider != raw, f'{label}: unknown override {raw} -> {provider}')
        require(provider.partition('@')[0] == raw, f'{label}: wrong module supplied by {provider}')
    reached = set()
    used_overrides = set()
    active = []
    memo = {}

    def visit(key):
        if key in memo:
            return memo[key]
        if key in active:
            cycle = active[active.index(key):] + [key]
            raise ValueError(f'{label}: import cycle: {" -> ".join(cycle)}')
        require(key in nodes, f'{label}: unresolved project module {key}')
        active.append(key)
        subtree = {key}
        for raw in nodes[key]['imports']:
            if raw in overrides:
                used_overrides.add(raw)
            target = overrides.get(raw, raw)
            if target in nodes:
                subtree.update(visit(target))
            else:
                require(raw in foundation, f'{label}: unresolved import {raw} in {key}')
        active.pop()
        memo[key] = subtree
        return subtree

    for key, expected in roots.items():
        closure = visit(key)
        require(type(expected) is int and len(closure) == expected,
                f'{label}: {key} reaches {len(closure)} project nodes, register says {expected}')
        reached.update(closure)
    require(used_overrides == set(overrides), f'{label}: unused overrides {set(overrides) - used_overrides}')
    return reached


def check_package(root, package, archived, foundations):
    directory = package['directory']
    directory_path = repo_path(root, directory)
    listed = [member for member in archived['members'] if member.endswith('.lean')]
    require(len(listed) == len(set(listed)) == package['selected_lean_files'] == archived['lean_file_count'],
            f'{directory}: inconsistent root inventory counts')
    members = {(PurePosixPath(directory) / relative_path(member)).as_posix() for member in listed}
    disk_members = {p.relative_to(root).as_posix() for p in directory_path.rglob('*.lean') if p.is_file()}
    require(members == disk_members, f'{directory}: archive member list differs from working tree: {members ^ disk_members}')
    graph_ref = relative_path(package['graph'])
    if graph_ref.parts[0] != CUTOUT:
        graph_ref = PurePosixPath(CUTOUT) / graph_ref
    graph = read_json(repo_path(root, graph_ref.as_posix()))
    version = graph['foundation']
    require(version == package['foundation'] and directory == graph['directory'],
            f'{directory}: graph version or directory differs from the batch register')
    require(version in foundations, f'{directory}: unknown foundation {version}')
    foundation = foundations[version]
    nodes = graph['nodes']
    paths = set()
    for key, node in nodes.items():
        path = node['path']
        name = key.partition('@')[0]
        require(re.fullmatch(MODULE, name) and ('@' not in key or key == 'NSE_NOH@FIX16'),
                f'{directory}: unknown project module key {key!r}')
        expected = PurePosixPath(name.replace('.', '/') + '.lean')
        require(PurePosixPath(path).parts[-len(expected.parts):] == expected.parts,
                f'{directory}: {key} cannot bind source {path}')
        source = repo_path(root, path)
        require(source.is_file() and source.suffix == '.lean', f'{directory}: missing Lean file {path}')
        require(path not in paths, f'{directory}: source listed twice: {path}')
        paths.add(path)
        require(key not in foundation, f'{directory}: project node masks foundation module {key}')
        imports, prelude = file_header(source)
        require(imports == node['imports'], f'{path}: actual imports {imports} differ from {node["imports"]}')
        require(prelude or 'Init' in foundation, f'{directory}: implicit Init not found for {key}')
    roots = graph['roots']
    require(set(roots) <= set(nodes), f'{directory}: unknown selected root keys {set(roots) - set(nodes)}')
    root_paths = {nodes[k]['path'] for k in roots}
    require(root_paths == members, f'{directory}: selected root paths differ from archive: {root_paths ^ members}')
    reached = check_view(directory, nodes, roots, {}, foundation)
    if 'launcher_view' in graph:
        view = graph['launcher_view']
        require(bool(view['roots']) and bool(view['overrides']), f'{directory}: empty launcher view')
        reached |= check_view(directory + ' (launcher)', nodes, view['roots'], view['overrides'], foundation)
    require(reached == set(nodes), f'{directory}: unreachable registered nodes {set(nodes) - reached}')
    require(len(paths) == package['reachable_project_paths'], f'{directory}: reachable project path total differs')
    return len(roots), paths


def check(root):
    file_header.cache_clear()
    root = root.resolve()
    cutout = root / CUTOUT
    batch = read_json(cutout / 'BATCH_71_IMPORT_CLOSURE.json')
    historical = read_json(cutout / 'HISTORICAL_PACKAGES.json')
    archived = {entry['directory']: entry for entry in historical['packages']}
    packages = batch['packages']
    known = {entry['directory'] for entry in packages}
    require(len(known) == len(packages) == len(archived) == len(historical['packages']) and known == set(archived),
            'batch directories differ from the historical package register')
    foundations = {k: foundation_modules(k, v) for k, v in batch['foundations'].items()}
    selected = 0
    paths = set()
    for package in packages:
        count, scope = check_package(root, package, archived[package['directory']], foundations)
        selected += count
        paths.update(scope)
        print(f'{package["directory"]}: {count} roots, {len(scope)} distinct project source paths')
    require(selected == historical['lean_file_paths'], 'total selected roots differs from the historical register')
    summary = batch['summary']
    expected = {'packages_closed': len(packages), 'selected_files': selected,
                'selected_files_closed': selected, 'selected_files_pending': 0,
                'unresolved_imports': 0, 'cycles': 0,
                'distinct_project_paths_including_launcher_variant': len(paths)}
    for key, value in expected.items():
        require(summary[key] == value, f'computed {key}={value}, register says {summary[key]}')
    print(f'Checked {selected} roots in {len(packages)} packages, {len(paths)} distinct project source paths, '
          f'{len(foundations)} recorded foundations.')


if __name__ == '__main__':
    try:
        check(ROOT)
    except (KeyError, OSError, TypeError, ValueError) as error:
        sys.exit(f'Import verification failed: {error}')
