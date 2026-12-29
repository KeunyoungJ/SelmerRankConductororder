"""Recheck the manuscript endpoints using a separate, pinned statement tree."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor

ROOT = Path(__file__).resolve().parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


DATA = ROOT / "Data/Statements"
PIN = "25d68c071b4859f800ddbe07a3d51f37830104d2"
ENDPOINT_CHECKS = ROOT / "Lean/SelmerRankManuscriptChecks.lean"
BRIDGES = (
    "CountingComparison", "ClosedPointApplication", "Atlas",
    "ShaEmbedding", "SAVBridge", "SAVProjective", "SAVWeierstrass",
    "SAVFiniteness", "ManuscriptGoals", "ShortFromVojta",
)
TARGETS = {
    "selmer_mean_by_conductor": (24957, 2614),
    "rank_bounds_with_sha_finiteness": (18325, 3069),
    "relative_rank_orbit_conductor": (18148, 1809),
    "short_rank_from_closed_point": (20360, 2796),
}


def source_tree(originals, destination):
    modules = {}
    for group in ("VojtaSources", "SAVSources"):
        modules.update(json.loads((DATA / f"{group}.json").read_text()))
    for name, (expected, _) in modules.items():
        relative = Path(name.replace(".", "/") + ".lean")
        source = originals / relative
        content = source.read_bytes()
        digest = hashlib.sha1(b"blob " + str(len(content)).encode() + b"\0" + content).hexdigest()
        require(digest == expected, f"Unexpected OpenAI source at {PIN}: {name}")
        path = destination / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, path)
    subprocess.run(["git", "apply", "--unidiff-zero", str(DATA / "vojta-4.36.patch")],
                   cwd=destination, check=True)
    return modules


def compile_module(destination, name, source_root):
    path = Path(name.replace(".", "/") + ".lean")
    source = source_root / path
    output = (destination / path).with_suffix(".olean")
    output.parent.mkdir(parents=True, exist_ok=True)
    arguments = ["lean", "-j1", "--root=" + str(source_root),
                 "-o", str(output), str(source)]
    if source_root != destination:
        arguments.insert(2, "-DwarningAsError=true")
    log = output.with_suffix(".log")
    with log.open("w") as f:
        result = subprocess.run(arguments, stdout=f, stderr=subprocess.STDOUT)
    require(result.returncode == 0, f"Lean failed: {log}")
    text = log.read_text()
    require("declaration uses `sorry`" not in text, f"Unverified declaration: {log}")
    print(name, flush=True)


def compile_statements(destination, modules):
    pending = set(modules)
    with ThreadPoolExecutor(max_workers=4) as pool:
        while pending:
            batch = sorted(n for n in pending if not (set(modules[n][1]) & pending))
            require(batch, "Cycle in source dependency list")
            jobs = [pool.submit(compile_module, destination, n, destination) for n in batch]
            for job in jobs:
                job.result()
            pending.difference_update(batch)


def check_axioms(log):
    expected = re.findall(r"^#print axioms (\S+)$",
                          (ROOT / "Lean/SelmerRankChecks.lean").read_text(), re.M)
    pattern = re.compile(r"^'([^\n]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)
    text = log.read_text()
    actual = []
    for match in pattern.finditer(text):
        name, deps = match.groups()
        if deps is not None:
            require(set(filter(None, re.split(r",\s*", deps.strip()))) <= ALLOWED_AXIOMS,
                    f"Unexpected axiom in {name}: {deps}")
        actual.append(name)
    require(not pattern.sub("", text).strip(), "Unexpected non-axiom output in strict log")
    require(expected == actual and len(set(actual)) == len(expected),
            "Axiom declaration names, order or cardinality differ")
    print(f"{len(actual)} public declarations checked; only standard axioms.", flush=True)
