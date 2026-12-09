#!/usr/bin/env python3
"""Verify the current source snapshot, exact statements, and transitive axioms."""

from __future__ import annotations

import argparse
import datetime as dt
import fcntl
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "verification"
EXPECTED_AUDIT_ROOTS = {
    "GeneralUniformTuran", "UniformTuran", "DensityHalesJewett", "ShelahHalesJewett"
}
FORBIDDEN_TOKENS = {"sorry", "admit", "axiom"}


class VerificationError(RuntimeError):
    pass


def require(condition: bool, message: str) -> None:
    if not condition:
        raise VerificationError(message)


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + "\n")


def strip_lean_literals(source: str) -> str:
    """Blank nested comments, strings, char literals, and escaped identifiers.

    Preserve line positions. This is a lexical screen, supplemented by actual
    compilation and Lean's transitive axiom collector, not a Lean parser.
    """
    result = list(source)
    i, size = 0, len(source)

    def blank(start: int, end: int) -> None:
        for k in range(start, end):
            if source[k] != "\n":
                result[k] = " "

    while i < size:
        start = i
        if source.startswith("--", i):
            end = source.find("\n", i)
            i = size if end < 0 else end
            blank(start, i)
        elif source.startswith("/-", i):
            i += 2
            depth = 1
            while i < size and depth:
                if source.startswith("/-", i):
                    depth += 1
                    i += 2
                elif source.startswith("-/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            require(depth == 0, "Unterminated Lean block comment")
            blank(start, i)
        elif source[i] == '"':
            i += 1
            while i < size:
                if source[i] == "\\":
                    i += 2
                elif source[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            else:
                raise VerificationError("Unterminated Lean string literal")
            blank(start, min(i, size))
        elif source[i] == "«":
            end = source.find("»", i + 1)
            require(end >= 0, "Unterminated escaped Lean identifier")
            i = end + 1
            blank(start, i)
        elif source[i] == "'":
            # A trailing apostrophe in an identifier is not a char literal.
            char = re.match(r"'(?:[^'\\\n]|\\(?:u\{[0-9a-fA-F]+\}|u[0-9a-fA-F]{4}|x[0-9a-fA-F]{2}|.))'", source[i:])
            if char and (i == 0 or not (source[i - 1].isalnum() or source[i - 1] in "_'")):
                i += len(char.group())
                blank(start, i)
            else:
                i += 1
        else:
            i += 1
    return "".join(result)


def lean_sources() -> dict[str, Path]:
    paths = list(ROOT.glob("*.lean"))
    for directory in ("GeneralUniformTuran", "Checks"):
        paths.extend((ROOT / directory).rglob("*.lean"))
    return {str(p.relative_to(ROOT)): p for p in sorted(paths) if p.is_file()}


def source_snapshot() -> dict[str, str]:
    paths = set(lean_sources().values())
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        paths.add(ROOT / name)
    for directory in ("scripts", "patches"):
        paths.update(p for p in (ROOT / directory).rglob("*")
                     if p.is_file() and p.suffix in {".py", ".sh", ".json", ".txt", ".patch"})
    return {str(p.relative_to(ROOT)): sha256(p.read_bytes()) for p in sorted(paths)}


def inspect_sources() -> dict[str, object]:
    sources = lean_sources()
    require("GeneralUniformTuran.lean" in sources and "Checks.lean" in sources,
            "Both mathematical and Checks root modules must exist")
    clean = {name: strip_lean_literals(p.read_text()) for name, p in sources.items()}
    problems = []
    for name, text in clean.items():
        for token in re.finditer(r"[\w']+", text):
            if token.group() in FORBIDDEN_TOKENS:
                problems.append(f"{name}:{text.count(chr(10), 0, token.start()) + 1}: {token.group()}")
    require(not problems, "Forbidden source placeholders/declarations: " + "; ".join(problems))
    modules = {name[:-5].replace("/", "."): name for name in sources}
    require(all(m in {"GeneralUniformTuran", "Checks"} or
                m.startswith(("GeneralUniformTuran.", "Checks.")) for m in modules),
            "A local Lean source lies outside the two audited module roots")
    imports = {}
    for module, path in modules.items():
        found = []
        for match in re.finditer(r"(?m)^\s*(?:public\s+)?import\s+([^\n]+)", clean[path]):
            found.extend(t for t in match.group(1).split() if t != "all")
        imports[module] = found

    def reachable(root: str) -> set[str]:
        visited, pending = set(), [root]
        while pending:
            module = pending.pop()
            if module in visited or module not in modules:
                continue
            visited.add(module)
            pending.extend(imports[module])
        return visited

    coverage = {}
    for root in ("GeneralUniformTuran", "Checks"):
        expected = {m for m in modules if m == root or m.startswith(root + ".")}
        missing = sorted(expected - reachable(root))
        require(not missing, f"Modules unreachable from {root}: {', '.join(missing)}")
        coverage[root] = sorted(expected)
    audit = clean.get("Checks/Axioms.lean", "")
    require("getModuleIdxFor?" in audit and "CollectAxioms.collectAndGet" in audit
            and "setExporting false" in audit,
            "Checks/Axioms.lean must use module provenance and inspect private declarations")
    return {
        "lean_files": len(sources),
        "lean_lines": sum(len(p.read_text().splitlines()) for p in sources.values()),
        "mathematical_files": len(coverage["GeneralUniformTuran"]),
        "check_files": len(coverage["Checks"]),
        "lexical_placeholder_scan": "passed",
        "root_reachability": coverage,
        "independent_check_files": sorted(name for name in sources if name.startswith("Checks/")),
        "lexical_declaration_keywords": {
            word: sum(len(re.findall(r"\b" + word + r"\b", text)) for text in clean.values())
            for word in ("theorem", "lemma", "def", "abbrev", "structure", "inductive", "example")
        },
    }


def git(package: Path, *args: str) -> bytes:
    proc = subprocess.run(["git", "-c", "color.ui=false", "-C", str(package), *args],
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    require(proc.returncode == 0, f"Git check failed in {package.name}: {proc.stderr.decode(errors='replace')}")
    return proc.stdout


def inspect_dependencies(lock: dict) -> dict[str, object]:
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    packages = {p["name"]: p for p in manifest["packages"]}
    require(set(packages) == set(lock["packages"]), "Manifest dependency set differs from dependency-lock.json")
    patch_info = lock["allowed_dependency_patch"]
    patch = (ROOT / patch_info["file"]).read_bytes()
    require(sha256(patch) == patch_info["sha256"], "Approved dependency patch hash changed")
    require((ROOT / "lean-toolchain").read_text().strip() == lock["lean_toolchain"],
            "Lean toolchain pin differs from the verification lock")
    results = {}
    for name, expected in sorted(lock["packages"].items()):
        entry = packages[name]
        require(entry["type"] == "git" and entry["rev"] == expected["rev"]
                and entry["url"] == expected["url"], f"Manifest pin mismatch: {name}")
        package = ROOT / manifest["packagesDir"] / name
        head = git(package, "rev-parse", "HEAD").decode().strip()
        require(head == expected["rev"], f"Dependency HEAD mismatch: {name}")
        diff = git(package, "diff", "--no-ext-diff", "--no-textconv", "--binary", "--no-renames", "--abbrev=7",
                   "--src-prefix=a/", "--dst-prefix=b/", "HEAD", "--")
        wanted = patch if name == patch_info["package"] else b""
        require(diff == wanted, f"Unexpected tracked dependency changes: {name}")
        untracked = git(package, "ls-files", "--others", "--exclude-standard", "-z").split(b"\0")
        require(not any(untracked), f"Untracked dependency files: {name}")
        ignored_lean = git(package, "ls-files", "--others", "-z", "--", "*.lean").split(b"\0")
        extra_lean = [p.decode() for p in ignored_lean if p and ".lake" not in Path(p.decode()).parts]
        require(not extra_lean, f"Untracked dependency Lean sources: {name}: {extra_lean}")
        results[name] = {"rev": head, "url": expected["url"],
                         "tracked_diff_sha256": sha256(diff), "approved_patch": bool(wanted)}
    return results


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", action="store_true", help="Test only the lexical scanner; no build or verification report")
    args = parser.parse_args()
    if args.self_test:
        sample = '-- sorry\n/- axiom /- admit -/ sorry -/\n"sorry \\\" axiom"\n\'a\'\n«sorry»\ntheorem x : True := by sorry\n'
        cleaned = strip_lean_literals(sample)
        found = [m.group() for m in re.finditer(r"[\w']+", cleaned) if m.group() in FORBIDDEN_TOKENS]
        require(found == ["sorry"], f"Lexical scanner self-test failed: {found}")
        require(cleaned.count("\n") == sample.count("\n"), "Lexical scanner changed line positions")
        print("Lexical scanner self-test passed; no final verification was run.")
        return 0

    OUT.mkdir(exist_ok=True)
    guard = (OUT / ".running.lock").open("w")
    try:
        fcntl.flock(guard, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except BlockingIOError:
        raise VerificationError("Another verification run is active") from None
    report = {
        "status": "running", "started_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
        "scope": "Current source build, expanded statement checks including the main characterization, and transitive axiom audit",
        "commands": [],
    }
    write_json(OUT / "verification.json", report)
    log = (OUT / "verify.log").open("w", buffering=1)

    def say(message: str) -> None:
        print(message, flush=True)
        log.write(message + "\n")

    def run(arguments: list[str], log_name: str) -> str:
        destination = OUT / log_name
        destination.parent.mkdir(parents=True, exist_ok=True)
        say("Running " + " ".join(arguments))
        started = time.monotonic()
        environment = dict(os.environ)
        environment.setdefault("LEAN_NUM_THREADS", "2")
        with destination.open("w") as output:
            proc = subprocess.Popen(arguments, cwd=ROOT, env=environment,
                                    stdout=output, stderr=subprocess.STDOUT)
            while True:
                try:
                    code = proc.wait(timeout=30)
                    break
                except subprocess.TimeoutExpired:
                    say(f"Still running ({int(time.monotonic() - started)} seconds): {log_name}")
        text = destination.read_text(errors="replace")
        report["commands"].append({"argv": arguments, "exit_code": code,
                                   "seconds": round(time.monotonic() - started, 3), "log": log_name})
        require(code == 0, f"Command failed with exit {code}; see verification/{log_name}")
        return text

    initial = None
    try:
        initial = source_snapshot()
        write_json(OUT / "source-before.json", initial)
        report["source_stats"] = inspect_sources()
        lock = json.loads((ROOT / "scripts/dependency-lock.json").read_text())
        report["dependencies_before"] = inspect_dependencies(lock)
        version = run(["scripts/lake.sh", "env", "lean", "--version"], "toolchain.log")
        require(f"version {lock['lean_version']}," in version and lock["lean_commit"] in version,
                "Actual Lean binary does not match the pinned version and commit")
        report["lean_version"] = lock["lean_version"]
        report["lean_commit"] = lock["lean_commit"]
        build = run(["scripts/lake.sh", "build", "GeneralUniformTuran", "Checks"], "build.log")
        local_warnings = re.findall(r"(?m)^warning:\s+(?:(?:[^\n]*/)?(?:GeneralUniformTuran|Checks)(?:/|\.lean))[^\n]*", build)
        report["local_build_warnings"] = local_warnings
        require(not local_warnings, "Local mathematical/check modules emitted build warnings")
        checks = report["source_stats"]["independent_check_files"]
        for path in checks:
            if path != "Checks/Axioms.lean":
                run(["scripts/lake.sh", "env", "lean", path], "checks/" + path[7:-5] + ".log")
        audit = run(["scripts/lake.sh", "env", "lean", "Checks/Axioms.lean"], "axioms.log")
        counts = {name: int(count) for name, count in re.findall(
            r"AXIOM_AUDIT_OK\s+([\w.]+):\s+(\d+) declarations", audit)}
        total = re.search(r"AXIOM_AUDIT_TOTAL\s+(\d+); allowed: propext, Classical.choice, Quot.sound", audit)
        require(set(counts) == EXPECTED_AUDIT_ROOTS and all(counts.values()),
                "Axiom audit did not report every required source-module root")
        require(total is not None and int(total.group(1)) == sum(counts.values()),
                "Axiom audit total is missing or inconsistent")
        report["axiom_audit"] = {"method": "source-module provenance, including private declarations",
                                  "counts": counts, "total": int(total.group(1)),
                                  "allowed": ["propext", "Classical.choice", "Quot.sound"]}
        report["dependencies_after"] = inspect_dependencies(lock)
        require(report["dependencies_before"] == report["dependencies_after"],
                "Dependency state changed during verification")
        final = source_snapshot()
        write_json(OUT / "source-after.json", final)
        require(initial == final, "Source/configuration/verification code changed during verification")
        report["source_freeze"] = {"passed": True, "files": len(initial),
                                   "snapshot_sha256": sha256(json.dumps(initial, sort_keys=True).encode())}
        report["status"] = "passed"
        say(f"Verification passed: {report['axiom_audit']['total']} audited declarations; source snapshot unchanged.")
    except (VerificationError, OSError, ValueError, KeyError, KeyboardInterrupt) as error:
        report["status"] = "failed"
        report["error"] = str(error) or type(error).__name__
        say("Verification failed: " + report["error"])
        if initial is not None:
            final = source_snapshot()
            write_json(OUT / "source-after.json", final)
            report["source_freeze"] = {"passed": initial == final,
                                       "changed_paths": sorted(k for k in initial.keys() | final.keys()
                                                               if initial.get(k) != final.get(k))}
    finally:
        report["finished_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
        write_json(OUT / "verification.json", report)
        log.close()
        guard.close()
    return 0 if report["status"] == "passed" else 1


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except VerificationError as error:
        print(str(error), file=sys.stderr)
        raise SystemExit(1)
