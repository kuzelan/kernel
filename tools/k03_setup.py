"""Offline K0.3 setup on the reference macOS host. Requires a fresh prefix."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import pwd
import resource
import runpy
import shutil
import signal
import subprocess
import sys
import time
import traceback

TOOLS = Path(__file__).resolve().parent
PREFIX = Path(pwd.getpwuid(os.getuid()).pw_dir) / "dev/kuzelan/kernel-k03-tools-v1"
CACHE = PREFIX / "cache"
ROOT = CACHE / "rocq"
OPAM = Path("/opt/homebrew/bin/opam")
DOWNLOADS = ROOT / "opam/download-cache"
ZIG = "zig-aarch64-macos-0.14.1"
SAIL = "0b223ed83f521ad87eaacd88186390fbaf0b944f63c6a04a3ebdf96a1ff5a60c"
SOURCES = "bc4a9ce03485ec169620e42c9e76965cf452ae54d4c999ca256ac9ba9e002725"
LIMITS = dict(seconds=3600, rss_kib=8 * 1024**2, prefix_kib=5 * 1024**2, total_kib=20 * 1024**2)


def digest(path, algorithm="sha256"):
    with path.open("rb") as file:
        return hashlib.file_digest(file, algorithm).hexdigest()


def check(path, expected, algorithm="sha256"):
    actual = digest(path, algorithm)
    if actual != expected:
        raise ValueError(f"{path}: unexpected {algorithm} {actual}")
    print(algorithm, actual, path, flush=True)


def verify_downloads(directory, records):
    # Only these named relative links are permitted, entirely within the cache.
    entries = {str(p.relative_to(directory)): p for p in directory.rglob("*")
               if p.is_symlink() or not p.is_dir()}
    if entries.keys() != records.keys():
        raise ValueError(f"download-cache mismatch: {entries.keys() ^ records.keys()}")
    for name, path in sorted(entries.items()):
        link = os.readlink(path) if path.is_symlink() else None
        if link != records[name]["symlink"]:
            raise ValueError(f"unexpected symlink: {path}")
        if not path.resolve(strict=True).is_relative_to(directory) or not path.is_file():
            raise ValueError(f"unexpected cache entry: {path}")
        check(path, path.name, Path(name).parts[0])
        check(path, records[name]["sha256"])


def verify_recipes(packages):
    for package, record in packages.items():
        relative = Path("packages") / package.split(".", 1)[0] / package
        recipe = next(ROOT / repo / relative for repo in ("repo-default", "repo-rocq")
                      if (ROOT / repo / relative).is_dir())
        files = {str(p.relative_to(recipe)): digest(p) for p in recipe.rglob("*") if p.is_file()}
        if (recipe != ROOT / record["repository"] / relative
                or files != record["package_recipe_and_auxiliary_files"]):
            raise ValueError(f"unexpected recipe: {package}")
        print(package, recipe, files, flush=True)


def run(*args, capture=False):
    print(time.time(), *args, flush=True)
    result = subprocess.run(["/usr/bin/time", "-l", *args], check=True,
                            stdout=subprocess.PIPE if capture else None, text=True)
    if capture:
        print(result.stdout, flush=True)
        return result.stdout


def install(archives):
    for name in ("home", "tmp", "clang", "bin", "opam", "repo-default", "repo-rocq"):
        (ROOT / name).mkdir(parents=True)
    (CACHE / "binutils").mkdir()
    os.chdir(ROOT)
    os.environ.clear()
    os.environ.update(
        HOME=str(ROOT / "home"), TMPDIR=str(ROOT / "tmp"), CLANG_MODULE_CACHE_PATH=str(ROOT / "clang"),
        PATH=f"{ROOT}/bin:{ROOT}/opam/k03/bin:/opt/homebrew/bin:/usr/bin:/bin:/usr/sbin:/sbin",
        OPAMROOT=str(ROOT / "opam"), OPAMJOBS="1", OPAMDOWNLOADJOBS="1", OPAMNODEPEXTS="true",
        OPAMREQUIRECHECKSUMS="true", OPAMFETCH="/usr/bin/false", OPAMCOLOR="never",
        GIT_TERMINAL_PROMPT="0", GIT_CEILING_DIRECTORIES=str(PREFIX), GIT_CONFIG_NOSYSTEM="1",
        MAKEFLAGS="-j1", DUNE_JOBS="1", DUNEOPT="-j1", DUNE_CACHE="disabled", CMAKE_BUILD_PARALLEL_LEVEL="1",
        LANG="en_US.UTF-8", LC_ALL="en_US.UTF-8", SOURCE_DATE_EPOCH="1735689600", ZERO_AR_DATE="1", TZ="UTC",
    )
    print(dict(os.environ), flush=True)
    check(OPAM, "ebbb6c5920bb0f71a38686db0737b8a69a01b70beec99cc10161af02e90ce7ef")
    check(Path(sys.executable), "6cc907e4a022fefc843bcd93954eaf5a2cbfc77a095640bfadeeed96154190c5")
    manifest = TOOLS / "k03_sources.json"
    check(manifest, SOURCES)
    sources = json.loads(manifest.read_text())
    for name, expected in sources["archives"].items():
        archive = archives / name
        if archive.resolve(strict=True) != archive or not archive.is_file():
            raise ValueError(f"expected a regular archive: {archive}")
        check(archive, expected)
    source = archives / "rocq/opam/download-cache"
    if source.resolve(strict=True) != source:
        raise ValueError(f"expected a local cache directory: {source}")
    verify_downloads(source, sources["download-cache"])

    tar = "/usr/bin/tar"
    run(tar, "-xf", archives / f"binutils/{ZIG}.tar.xz", "-C", CACHE / "binutils", ZIG + "/zig", ZIG + "/LICENSE")
    run(tar, "-xf", archives / "rocq/upstream.tgz")
    run(tar, "-xf", archives / "rocq/cmake.tgz")
    run("/usr/bin/unzip", "-q", archives / "rocq/z3.zip")
    run(tar, "-xf", archives / "rocq/opam/repo/default.tar.gz", "-C", "repo-default")
    run(tar, "-xf", archives / "rocq/opam/repo/rocq-released.tar.gz", "-C", "repo-rocq")
    verify_recipes(sources["packages"])
    zig = CACHE / "binutils" / ZIG / "zig"
    check(zig, "b3de43be2f2a65738c11d6bba5520e3e2f75a3aadbedd4ac3640a6a107fcd593")
    Path("bin/cmake").symlink_to("../cmake-4.1.2-macos-universal/CMake.app/Contents/bin/cmake")
    Path("bin/z3").symlink_to("../z3-5.5.0-arm64-osx-13.3/bin/z3")
    check(Path("bin/cmake"), "7fe35db47a04d840a8b842ede10996b83b471d09625185722bc304cc087d06a4")
    check(Path("bin/z3"), "f14c495a26147f522d49e0ee82f875163b36599d39ebbaa8e6559f669f0e56b0")
    for cmd in ((zig, "version"), (zig, "-cc1as", "-version"), (zig, "ld.lld", "--version"),
                ("bin/cmake", "--version"), ("bin/z3", "--version"), (OPAM, "--version"), ("cc", "--version")):
        run(*cmd)

    run(OPAM, "init", "--bare", "--no-opamrc", "--no-setup", "--yes", "--shell=sh", "default", ROOT / "repo-default")
    run(OPAM, "repo", "add", "--yes", "--set-default", "--rank=2", "rocq-released", ROOT / "repo-rocq")
    shutil.copytree(source, DOWNLOADS, symlinks=True)
    verify_downloads(DOWNLOADS, sources["download-cache"])
    run(tar, "-xf", DOWNLOADS / "sha256/0b" / SAIL, "sail-0.20.3/src/sail_coq_backend")
    run(OPAM, "switch", "create", "k03", "5.2.1", "--yes", "--no-install", "--jobs=2")
    os.environ["OPAMSWITCH"] = "k03"
    packages = sorted(sources["packages"])
    run(OPAM, "install", "--yes", "--no-depexts", *packages)
    output = run(OPAM, "list", "--installed", "--columns=name,version", "--short", capture=True)
    if sorted(".".join(line.split()) for line in output.splitlines() if line.strip()) != packages:
        raise ValueError("wrong installed packages")


def model():
    generated, checked = CACHE / "model/full", CACHE / "checked/full"
    generated.parent.mkdir()
    checked.parent.mkdir()
    run(sys.executable, "-I", "-B", TOOLS / "k03_generate.py", ROOT, generated)
    run(sys.executable, "-I", "-B", TOOLS / "k03_compile.py", ROOT, generated, checked)
    run(sys.executable, "-I", "-B", TOOLS / "k03_pins.py", CACHE)


def disk_measurement(roots, log, building):
    # A poll yields control while du runs, including during churn retries.
    # If an additional root contains the prefix, measure the prefix separately
    # for its own cap without adding it twice to the aggregate.
    batches = [roots] if PREFIX in roots else [roots, [PREFIX]]
    sizes = {}
    for batch in batches:
        for attempt in range(1, 5):
            start = time.monotonic()
            with subprocess.Popen(["/usr/bin/du", "-sk", *batch], stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE, env={"LC_ALL": "C"}) as proc:
                try:
                    while True:
                        try:
                            output, error = proc.communicate(timeout=0.05)
                            break
                        except subprocess.TimeoutExpired:
                            if time.monotonic() - start >= 30:
                                proc.kill()
                                output, error = proc.communicate()
                                print(time.time(), "du timed out", batch, output, error, file=log, flush=True)
                                raise RuntimeError("disk measurement timed out")
                            yield None
                finally:
                    if proc.poll() is None:
                        proc.kill()
                        proc.communicate()
                if proc.returncode == 0:
                    values = {Path(os.fsdecode(name)): int(size) for size, name in
                              (row.split(b"\t", 1) for row in output.splitlines())}
                    if values.keys() != set(batch) or min(values.values()) < 0 or error:
                        print(time.time(), "invalid du output", batch, output, error, file=log, flush=True)
                        raise RuntimeError("incomplete disk measurement")
                    sizes.update(values)
                    break
                print(time.time(), "du failed", attempt, batch, proc.returncode, output, error, file=log, flush=True)
                errors = os.fsdecode(error).splitlines()
                if (not building or proc.returncode != 1 or not errors or attempt == 4
                        or any(not line.startswith(f"du: {PREFIX}/") or not line.endswith(": No such file or directory")
                               for line in errors)):
                    raise RuntimeError("disk measurement failed")
                yield None
    yield sizes[PREFIX], sum(sizes[root] for root in roots)


def supervise(archives, also_count=()):
    start = time.monotonic()
    os.umask(0o077)
    if PREFIX.resolve() != PREFIX or any(os.path.lexists(p / ".git") for p in PREFIX.parents):
        raise ValueError("prefix must be outside Git with no symlink ancestors")
    # Load the same bounded process sampler and nested-session tracker as the
    # trial verifier, including when this script is invoked with isolated Python.
    watch = runpy.run_path(str(TOOLS / "k03_verify.py"))
    PREFIX.mkdir(mode=0o700)
    roots = watch["storage_roots"]([PREFIX, archives, *also_count])
    if PREFIX in roots:
        roots.remove(PREFIX)
        roots.insert(0, PREFIX)  # du counts shared hard links in argument order.

    stopped = None

    def stop(signum, frame):
        nonlocal stopped
        stopped = signum  # Never raise between fork and acquiring the child PID.

    with (PREFIX / "samples.jsonl").open("x") as history, (PREFIX / "setup.log").open("x") as log:
        print(json.dumps([time.time(), LIMITS, list(map(str, roots))]), file=history, flush=True)
        pid = status = disk = None
        known, groups = {}, {}
        scan = disk_measurement(roots, log, building=False)
        final_scan = False
        next_disk = 0
        handlers = {sig: signal.signal(sig, stop) for sig in (signal.SIGHUP, signal.SIGTERM, signal.SIGINT)}
        try:
            while True:
                if stopped is not None:
                    raise InterruptedError(f"supervisor stopped by {signal.Signals(stopped).name}")
                elapsed = time.monotonic() - start
                if elapsed >= LIMITS["seconds"] - 2:
                    raise RuntimeError("setup wall limit reached")
                table = watch["processes"]()
                if pid is not None and status is None:
                    known = watch["family"](table, pid, known, groups)
                    peak = max((table[member][2] for member in known), default=0)
                    members = {p: [*table[p][:3], os.fsdecode(table[p][3])] for p in known}
                    print(json.dumps([elapsed, peak, disk, members]), file=history, flush=True)
                    if peak >= LIMITS["rss_kib"]:
                        raise RuntimeError("setup RSS limit reached")
                    done, result = os.waitpid(pid, os.WNOHANG)
                    if done:
                        status = result
                        if watch["family"](watch["processes"](), pid, known, groups):
                            raise RuntimeError("descendants survived setup")
                if scan is None and (status is not None or elapsed >= next_disk):
                    final_scan = status is not None
                    scan = disk_measurement(roots, log, building=not final_scan)
                if scan is not None:
                    reading = next(scan)
                    if reading is not None:
                        scan.close()
                        scan = None
                        prefix_size, disk = reading
                        print(json.dumps({"seconds": time.monotonic() - start, "prefix_kib": prefix_size,
                                          "total_kib": disk, "final": final_scan}), file=history, flush=True)
                        if prefix_size >= LIMITS["prefix_kib"] or disk >= LIMITS["total_kib"]:
                            raise RuntimeError("setup disk limit reached")
                        next_disk = elapsed + 10
                        if final_scan:
                            break
                        if pid is None and stopped is None:
                            pid = os.fork()
                            if pid == 0:
                                try:
                                    os.setsid()
                                    for sig in handlers:
                                        signal.signal(sig, signal.SIG_DFL)
                                    os.dup2(log.fileno(), 1)
                                    os.dup2(log.fileno(), 2)
                                    install(archives)
                                    model()
                                except BaseException:
                                    traceback.print_exc()
                                    os._exit(1)
                                os._exit(0)
                time.sleep(0.2)
        finally:
            try:
                if pid is not None and (status is None or known.keys() - {pid}):
                    try:
                        known = watch["kill_tree"](pid, known, groups)
                    except (OSError, subprocess.SubprocessError):
                        # If ps fails, also try the last known owned groups.
                        for pgid in {pid, *groups}:
                            try:
                                os.killpg(pgid, signal.SIGKILL)
                            except ProcessLookupError:
                                pass
                        raise
                    finally:
                        if status is None:
                            try:
                                os.kill(pid, signal.SIGKILL)
                            except ProcessLookupError:
                                pass
                            deadline = time.monotonic() + 5
                            while not os.waitpid(pid, os.WNOHANG)[0]:
                                if time.monotonic() >= deadline:
                                    raise RuntimeError("setup worker did not exit after SIGKILL")
                                time.sleep(0.05)
                    watch["confirm_tree_gone"](pid, known, groups)
            finally:
                if scan is not None:
                    scan.close()
                for sig, handler in handlers.items():
                    signal.signal(sig, handler)
        peak = resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        elapsed = time.monotonic() - start
        print(f"{elapsed:.3f} seconds, max RSS {peak} bytes, status {status}", file=log)
        if stopped or elapsed >= LIMITS["seconds"] or status or peak >= 1024 * LIMITS["rss_kib"]:
            raise SystemExit(f"setup failed, see {log.name}")
    print("K0.3 setup finished", PREFIX)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archives", type=Path)
    parser.add_argument("--also-count", type=Path, action="extend", nargs="+", default=[],
                        help="additional model caches, setup prefixes or evidence in the aggregate 20 GiB budget")
    args = parser.parse_args()
    supervise(args.archives.absolute(), args.also_count)
