"""Generate Lean course imports from the reviewed level catalog."""

import argparse
import csv
import re
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
IDENTIFIER = re.compile(r"[A-Za-z][A-Za-z0-9_]*")


def replace_imports(path, prefix, modules):
    text = path.read_text(encoding="utf-8")
    lines = text.splitlines()
    selected = [i for i, line in enumerate(lines)
                if line.startswith("import " + prefix)]
    if selected and selected != list(range(selected[0], selected[-1] + 1)):
        raise ValueError(f"{path}: keep generated imports in one contiguous block")
    start = selected[0] if selected else 0
    end = selected[-1] + 1 if selected else start
    lines[start:end] = ["import " + prefix + module for module in modules]
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Report drift without writing")
    args = parser.parse_args()
    with (ROOT / "curriculum/levels.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    worlds = defaultdict(dict)
    for row in rows:
        world, module = row["world"], row["module"]
        if not all(IDENTIFIER.fullmatch(name) for name in [world, module]):
            raise ValueError(f"Invalid module in {row['id']}")
        level = int(row["level"])
        if level in worlds[world]:
            raise ValueError(f"Duplicate coordinate {world}/{level}")
        if not (ROOT / "Game/Levels" / world / (module + ".lean")).is_file():
            raise ValueError(f"Missing source {world}/{module}")
        worlds[world][level] = module
    if not worlds:
        raise ValueError("Empty catalog")

    changes = {}
    for world, levels in worlds.items():
        indices = sorted(levels)
        if indices != list(range(1, len(levels) + 1)):
            raise ValueError(f"Nonconsecutive levels in {world}")
        path = ROOT / "Game/Levels" / (world + ".lean")
        changes[path] = replace_imports(path, f"Game.Levels.{world}.", [levels[i] for i in indices])
    changes[ROOT / "Game.lean"] = replace_imports(ROOT / "Game.lean", "Game.Levels.", worlds)
    proofs = ROOT / "OdysseyProofs.lean"
    imports = ["import OdysseyProofs." + world for world in worlds]
    changes[proofs] = "\n".join([*imports, "import OdysseyProofs.Compare", ""])
    for path, content in changes.items():
        if path.read_text(encoding="utf-8") == content:
            continue
        if args.check:
            raise ValueError(f"Run python scripts/sync_course.py to update {path.relative_to(ROOT)}")
        path.write_text(content, encoding="utf-8", newline="\n")
        print(path.relative_to(ROOT))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError) as exc:
        sys.exit(str(exc))
