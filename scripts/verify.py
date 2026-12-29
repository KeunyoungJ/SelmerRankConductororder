"""Verify the source hashes and endpoint logs and reproduce its statement bridges."""
import argparse
import hashlib
import os
from pathlib import Path
import re

from verification import (
    ALLOWED_AXIOMS, ENDPOINT_CHECKS, BRIDGES, ROOT, TARGETS, check_axioms,
    compile_module, compile_statements, require, source_tree,
)


DATA = ROOT / "Data/Verification"
MANIFEST = ROOT / "SHA256SUMS"


def closure(dependency_log):
    text = dependency_log.read_text()
    require("error:" not in text and "warning:" not in text, "Endpoint diagnostics")
    expected = re.findall(r"^#print axioms (\S+)$", ENDPOINT_CHECKS.read_text(), re.M)
    axioms = re.findall(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", text, re.M)
    require([name for name, _ in axioms] == expected, "Unexpected endpoint list")
    for name, values in axioms:
        require(set(values.split(", ")) <= ALLOWED_AXIOMS, name)
    roots = re.findall(r"^(\S+) \| closure (\d+) \| type (\d+)$", text, re.M)
    require([root for root, _, _ in roots] == expected[:-1], "Unexpected closure roots")
    result = {}
    for root, size, types in roots:
        rows = re.findall(r"^" + re.escape(root) + r" \| (proof|type) \| (\S+) \| (\S+)$", text, re.M)
        require(len(rows) == int(size) == len({name for _, _, name in rows}), root)
        require(sum(kind == "type" for kind, _, _ in rows) == int(types), root)
        require(int(types) == TARGETS[root.split(".")[-1]][1], "Type closure changed")
        result[root] = {name: (kind, module) for kind, module, name in rows}
    return result


def endpoints(path):
    reference = DATA / "Final-dependencies.log"
    current = closure(path)
    require(current == closure(reference), "Unexpected proof dependency paths")
    old = DATA / "TypeReference.log"
    start = "SelmerRank.HigherRecord.selmer_mean_by_conductor {K"
    before = old.read_text().split(start, 1)[1]
    after = path.read_text().split(start, 1)[1]
    require(before.split() == after.split(), "Endpoint types or axioms changed")
    previous = closure(old)
    for root, deps in current.items():
        require({name: info for name, info in deps.items() if info[0] == "type"} ==
                {name: info for name, info in previous[root].items() if info[0] == "type"}, root)
        print(root, len(deps), "type", sum(kind == "type" for kind, _ in deps.values()))
    print("Endpoint types, type dependencies and standard axioms verified.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="Unpatched OpenAI/math lean/ directory")
    parser.add_argument("--output", type=Path, help="New statement and bridge directory")
    args = parser.parse_args()
    require(bool(args.output) == bool(args.source), "Supply both --source and --output")
    entries = [line.split(maxsplit=1) for line in MANIFEST.read_text().splitlines()]
    names = {name for _, name in entries}
    require(len(names) == len(entries), "Duplicate manifest entry")
    sources = {str(path.relative_to(ROOT)) for path in (ROOT / "Lean").rglob("*.lean")}
    require(sources == {name for name in names if name.startswith("Lean/")}, "Lean source list changed")
    for digest, name in entries:
        require(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name)
    print(f"{len(entries)} hashes match.")
    check_axioms(DATA / "Final-axioms.log")
    if not args.source:
        endpoints(DATA / "Final-dependencies.log")
        return
    destination = args.output.resolve()
    destination.mkdir(parents=True, exist_ok=False)
    os.environ["LEAN_PATH"] = str(destination) + os.pathsep + os.environ["LEAN_PATH"]
    compile_statements(destination, source_tree(args.source.resolve(), destination))
    for bridge in BRIDGES:
        compile_module(destination, "SelmerRankManuscript." + bridge, ROOT / "Lean")
    for name in ("SelmerRankManuscript", "SelmerRankManuscriptChecks"):
        compile_module(destination, name, ROOT / "Lean")
    endpoints(destination / "SelmerRankManuscriptChecks.log")


if __name__ == "__main__":
    main()
