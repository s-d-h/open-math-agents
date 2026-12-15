#!/usr/bin/env python3
"""Build the listed Lean sources from scratch and check the reported axioms."""
import argparse
import concurrent.futures as futures
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
TARGETS = ["PowerEight.last_even", "PowerEight.proved", "PowerEight.cubes", "OMA.solution"]
AXIOMS = "[propext, Classical.choice, Quot.sound]"


def manifest():
    names = []
    deps = {}
    seen = {"Mathlib"}
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, filename = line.split()
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*\.lean", filename):
            raise RuntimeError(f"Invalid module path {filename!r}")
        name = filename[:-5]
        if name in seen:
            raise RuntimeError(f"Duplicate module {name}")
        data = (ROOT / filename).read_bytes()
        if hashlib.sha256(data).hexdigest() != digest:
            raise RuntimeError(f"Source changed in {filename}")
        imports = set(re.findall(r"^import (\S+)", data.decode(), re.M))
        if imports - seen:
            raise RuntimeError(f"Missing or out-of-order imports for {name}: {imports - seen}")
        names.append(name)
        seen.add(name)
        deps[name] = imports
    if names[-1] != "A284343":
        raise RuntimeError("Expected A284343 at end of manifest")
    extra = {p.stem for p in ROOT.glob("*.lean")} - set(names)
    if extra:
        raise RuntimeError(f"Unlisted Lean sources: {sorted(extra)}")
    return names, deps


def build(out, jobs):
    names, deps = manifest()
    env = os.environ.copy()
    # Resolve paths in the calling project before entering the source directory.
    paths = [str(Path(p).resolve()) for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join([str(out), *paths])
    version = subprocess.check_output(["lean", "--version"], env=env, cwd=ROOT, text=True)
    print(version.strip(), flush=True)
    if "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" not in version:
        raise RuntimeError("Expected the pinned Lean 4.33.1 compiler. See README.md.")
    print(f"Rebuilding {len(names)} modules in {out}", flush=True)

    def check(name):
        log = out / (name + ".log")
        cmd = ["lean", "--trust=0", "-j1", "-o", str(out / (name + ".olean")), name + ".lean"]
        with log.open("wb") as fp:
            process = subprocess.run(cmd, cwd=ROOT, stdin=subprocess.DEVNULL,
                                     stdout=fp, stderr=subprocess.STDOUT, env=env)
        text = log.read_text(errors="replace")
        if process.returncode or re.search(
            r"error:|sorryAx|declaration uses .sorry.|ofReduceBool|ofReduceNat", text
        ):
            raise RuntimeError(f"Lean failed on {name}. See {log}")
        if name == "A284343":
            for theorem in TARGETS:
                line = f"'{theorem}' depends on axioms: {AXIOMS}"
                if line not in text:
                    raise RuntimeError(f"Unexpected axiom report for {theorem}. See {log}")
                print(line, flush=True)

    done = {"Mathlib"}
    pending = dict.fromkeys(names)
    active = {}
    with futures.ThreadPoolExecutor(jobs) as pool:
        while pending or active:
            for name in list(pending):
                if len(active) >= jobs:
                    break
                if deps[name] <= done:
                    active[pool.submit(check, name)] = name
                    del pending[name]
            if not active:
                raise RuntimeError("No buildable module")
            finished, _ = futures.wait(active, return_when=futures.FIRST_COMPLETED)
            for task in finished:
                task.result()
                name = active.pop(task)
                done.add(name)
                print(f"[{len(done)-1}/{len(names)}] {name}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1, help="number of parallel Lean processes")
    parser.add_argument("--check-sources", action="store_true",
                        help="only check source hashes and dependency order")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.check_sources:
        print(f"{len(manifest()[0])} verified source hashes in dependency order")
        return
    out = Path(tempfile.mkdtemp(prefix="a284343-replay-"))
    build(out, args.jobs)


if __name__ == "__main__":
    main()
