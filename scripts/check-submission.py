#!/usr/bin/env python3
"""Fast repository checks that mirror the Palomar-facing file constraints."""

from __future__ import annotations

import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent.parent
README = (
    "For more information, please visit "
    "[https://github.com/DiarHaidary/nelson-nguyen-sparse-fock]"
    "(https://github.com/DiarHaidary/nelson-nguyen-sparse-fock)\n"
)
CONFIGS = (
    "comparator-full-independence.json",
    "comparator-exact-s.json",
    "comparator-limited-independence.json",
)
ALLOWED_CONFIG_KEYS = {
    "challenge_module",
    "solution_module",
    "theorem_names",
    "definition_names",
    "permitted_axioms",
    "enable_nanoda",
}
COMPILED_SUFFIXES = {
    ".olean", ".ilean", ".a", ".bc", ".dll", ".dylib", ".o", ".obj", ".so", ".trace"
}


def module_path(module: str) -> Path:
    return ROOT.joinpath(*module.split(".")).with_suffix(".lean")


def main() -> None:
    assert (ROOT / "README.md").read_text(encoding="utf-8") == README
    assert (ROOT / "LICENSE").is_file()
    assert (ROOT / "lake-manifest.json").is_file()

    tracked_size = 0
    for path in ROOT.rglob("*"):
        relative = path.relative_to(ROOT)
        if ".git" in relative.parts or ".lake" in relative.parts or ".cache" in relative.parts:
            continue
        assert not path.is_symlink(), f"symlink is not permitted: {relative}"
        if not path.is_file():
            continue
        tracked_size += path.stat().st_size
        assert path.suffix.lower() not in COMPILED_SUFFIXES, f"compiled artifact: {relative}"
        head = path.read_bytes()[:160]
        assert not head.startswith(b"version https://git-lfs.github.com/spec/v1"), f"Git LFS pointer: {relative}"
    assert tracked_size <= 500 * 1024 * 1024

    for name in CONFIGS:
        path = ROOT / name
        config = json.loads(path.read_text(encoding="utf-8"))
        assert set(config) <= ALLOWED_CONFIG_KEYS
        assert config["theorem_names"]
        assert config.get("definition_names", []) == []
        assert config["permitted_axioms"] == ["propext", "Quot.sound", "Classical.choice"]
        assert config.get("enable_nanoda") is True
        challenge = module_path(config["challenge_module"])
        solution = module_path(config["solution_module"])
        assert challenge.is_file() and solution.is_file()
        source = challenge.read_text(encoding="utf-8")
        assert len(source.encode("utf-8")) <= 100 * 1024
        assert len(source.splitlines()) <= 1000
        imports = [line.removeprefix("import ").strip() for line in source.splitlines() if line.startswith("import ")]
        assert imports and all(item == "Mathlib" or item.startswith("Mathlib.") for item in imports)

    print(f"submission checks passed; non-build tree size {tracked_size} bytes")


if __name__ == "__main__":
    main()
