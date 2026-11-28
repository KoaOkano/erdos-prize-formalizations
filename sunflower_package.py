"""Prepare a small Lake workspace for the published sunflower theorem on Linux."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from verify import SUNFLOWER

ROOT = Path(__file__).resolve().parent
MATHLIB = {"mathlib", "plausible", "LeanSearchClient", "importGraph", "proofwidgets",
           "aesop", "Qq", "batteries", "Cli"}
AUXILIARY = {
    "lemmata": ("Lemmata", "lean", "a2dd430f283febd755a6ee6932d0b0fdabfb330c"),
    "fixed-point-theorems": ("FixedPointTheorems", ".", "770940ddf9878cf61952ed53d910b92bca841838"),
}


def git(directory, *args):
    return subprocess.check_output(["git", "-C", directory, *args], text=True).strip()


def configure(upstream, project):
    """Use original module sources, toolchain, dependency pins and portability patches."""
    if git(upstream, "rev-parse", "HEAD") != SUNFLOWER:
        raise ValueError("The upstream checkout must be at " + SUNFLOWER)
    git(upstream, "diff", "--exit-code", "HEAD", "--", "lean")
    lean = upstream / "lean"
    manifest = json.loads((lean / "lake-manifest.json").read_text("utf8"))
    # Lake serializes names containing hyphens with Lean identifier quotes.
    by_name = {entry["name"].removeprefix("«").removesuffix("»"): entry
               for entry in manifest["packages"]}
    project.mkdir(exist_ok=False)
    shutil.copyfile(lean / "lean-toolchain", project / "lean-toolchain")
    auxiliary = project / "sources"
    auxiliary.mkdir()
    sources = {"OAI": lean, "Prize": ROOT}
    for name, (library, subdir, revision) in AUXILIARY.items():
        entry = by_name[name]
        if entry["rev"] != revision:
            raise ValueError(f"Unexpected upstream revision for {name}")
        package = auxiliary / name
        package.mkdir()
        git(package, "init", "--quiet")
        git(package, "fetch", "--quiet", "--depth=1", entry["url"], revision)
        git(package, "checkout", "--quiet", "--detach", revision)
        git(package, "apply", lean / "patches" / (name + "-lean4341.patch"))
        sources[library] = package / subdir

    mathlib = by_name["mathlib"]
    config = ['name = "sunfloweraudit"', '', '[[require]]', 'name = "mathlib"',
              'git = ' + json.dumps(mathlib["url"]), 'rev = ' + json.dumps(mathlib["rev"])]
    for library, source in sources.items():
        relative = Path(os.path.relpath(source, project)).as_posix()
        config.extend(['', '[[lean_lib]]', 'name = ' + json.dumps(library),
                       'srcDir = ' + json.dumps(relative)])
        if library in {"OAI", "FixedPointTheorems"}:
            config.extend(['[lean_lib.leanOptions]', 'autoImplicit = false'])
    (project / "lakefile.toml").write_text("\n".join(config) + "\n", "utf8")
    manifest["name"] = "sunfloweraudit"
    manifest["packagesDir"] = ".lake/packages"
    manifest["packages"] = [entry for entry in manifest["packages"] if entry["name"] in MATHLIB]
    if {entry["name"] for entry in manifest["packages"]} != MATHLIB:
        raise ValueError("Incomplete Mathlib dependency lock")
    (project / "lake-manifest.json").write_text(json.dumps(manifest, indent=2) + "\n", "utf8")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("upstream", type=Path, help="Verified Git checkout of openai/math")
    parser.add_argument("project", type=Path, help="New directory for the Lake package")
    args = parser.parse_args()
    configure(args.upstream.resolve(), args.project.resolve())
