"""Check the published curriculum against the files, the compiled game, and Lean."""

import csv
import json
import re
import subprocess
import sys
import tempfile
from collections import Counter
from graphlib import TopologicalSorter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    with (ROOT / "curriculum/levels.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    data = json.loads((ROOT / ".lake/gamedata/game.json").read_text(encoding="utf-8"))
    check(rows, "empty curriculum")
    ids = {row["id"] for row in rows}
    check(len(ids) == len(rows), "duplicate stable ID")
    graph = {row["id"]: row["prerequisites"].split() for row in rows}
    check(all(p in ids for deps in graph.values() for p in deps), "unknown prerequisite")
    tuple(TopologicalSorter(graph).static_order())
    check(Counter(row["world"] for row in rows) == data["worldSize"], "world sizes differ")
    modules = set()
    coordinates = set()
    proof_names = set()
    prompts = set()
    audit = ["import Game", "import OdysseyProofs", "import OdysseyProofs.Compare"]
    for row in rows:
        world, module, proof = (row[k] for k in ("world", "module", "proof"))
        level = int(row["level"])
        check(all(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", s) for s in (world, module, proof)), row)
        path = ROOT / "Game/Levels" / world / f"{module}.lean"
        src = path.read_text(encoding="utf-8")
        check(path not in modules and (world, level) not in coordinates, row)
        check((world, proof) not in proof_names, row)
        modules.add(path)
        coordinates.add((world, level))
        proof_names.add((world, proof))
        check(f'World "{world}"' in src.splitlines() and f'Level {level}' in src.splitlines(), row)
        check(row["objective"].strip() and "Hint " in src and "Conclusion " in src, row)
        check(1 <= level <= data["worldSize"][world], row)
        entry = data["worlds"]["nodes"][world]["levels"][level - 1]
        check(f'Title "{entry["title"]}"' in src.splitlines(), row)
        check(entry["statement"] not in prompts, f"duplicate statement: {row['id']}")
        prompts.add(entry["statement"])
        audit.append(f"audit_level MyGame.{world}.level{level} against OdysseyTest.{world}.{proof}")
    check(modules == set((ROOT / "Game/Levels").glob("*/*.lean")), "unregistered level file")
    with tempfile.TemporaryDirectory() as folder:
        runner = Path(folder) / "Audit.lean"
        runner.write_text("\n".join(audit) + "\n", encoding="utf-8")
        subprocess.run(["lake", "env", "lean", str(runner)], cwd=ROOT, check=True)
    print(f"Verified {len(rows)} level IDs, compiled statements and proof axiom sets.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, OSError, subprocess.CalledProcessError) as exc:
        sys.exit(str(exc))
