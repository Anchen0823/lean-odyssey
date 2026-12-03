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

from course_compatibility import check_compatibility
from course_coverage import subject_report

ROOT = Path(__file__).resolve().parents[1]


def check(condition, message):
    if not condition:
        raise ValueError(message)


def main():
    with (ROOT / "curriculum/levels.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    data = json.loads((ROOT / ".lake/gamedata/game.json").read_text(encoding="utf-8"))
    check(rows, "empty curriculum")
    subject_report(rows)
    ids = {row["id"] for row in rows}
    check(len(ids) == len(rows), "duplicate stable ID")
    graph = {row["id"]: row["prerequisites"].split() for row in rows}
    check(all(p in ids for deps in graph.values() for p in deps), "unknown prerequisite")
    tuple(TopologicalSorter(graph).static_order())
    check(Counter(row["world"] for row in rows) == data["worldSize"], "world sizes differ")
    # An appended world must not become a prerequisite for an earlier, published world.
    world_order = {world: i for i, world in enumerate(dict.fromkeys(row["world"] for row in rows))}
    for parent, child in data["worlds"]["edges"]:
        check(world_order[parent] < world_order[child], f"backward world dependency: {parent} → {child}")
    check_compatibility(ROOT, rows, data)
    modules = set()
    coordinates = set()
    proof_names = set()
    prompts = {}
    rows_by_id = {row["id"]: row for row in rows}
    published = {(row["world"].lower(), row["level"]) for row in rows}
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
        mode = row["mode"]
        check(mode in {"教学", "底层", "工程", "挑战"}, row)
        check(row["objective"].strip() and "Conclusion " in src, row)
        has_hint = any(line.lstrip().startswith("Hint ") for line in src.splitlines())
        check(has_hint == (mode != "挑战"), f"hint policy differs for {row['id']}")
        check(1 <= level <= data["worldSize"][world], row)
        entry = data["worlds"]["nodes"][world]["levels"][level - 1]
        check(f'Title "{entry["title"]}"' in src.splitlines(), row)
        inventory = json.loads((ROOT / f".lake/gamedata/level__{world}__{level}.json").read_text(encoding="utf-8"))
        links = re.findall(r"\]\(\.\./([a-z]+)/([0-9]+)\)", inventory["introduction"])
        if row["prerequisites"]:
            check(links and all(link in published for link in links), f"{row['id']}: missing or broken review lesson")
        if mode != "挑战":
            proof_body = src.split("Statement ", 1)[1].split(":= by", 1)[1].lstrip()
            first_hints = re.match(r'(?:Hint [^\n]+\n\s*)+', proof_body)
            check(first_hints and "`" in first_hints[0], f"{row['id']}: no concrete input at the initial goal")
        for field in ("theorems", "definitions"):
            groups = Counter(item["category"] for item in inventory[field] if not item["hidden"])
            small = {name: count for name, count in groups.items() if count < 6}
            check(not small, f"{row['id']}: {field} categories have fewer than six entries: {small}")
        for command, field in [("NewTactic", "tactics"), ("NewDefinition", "definitions"), ("NewTheorem", "theorems")]:
            declared = {name.strip("«»") for line in src.splitlines() if line.startswith(command + " ")
                        for name in line.split()[1:]}
            unlocked = {item["name"] for item in inventory[field] if item["new"]}
            missing = declared - unlocked
            check(not missing, f"{row['id']}: missing student inventory for {sorted(missing)}")
            if command == "NewTactic":
                examples = re.findall(r"`([^`]+)`", inventory["introduction"])
                for tactic in declared:
                    check(any(example.split(maxsplit=1)[:1] == [tactic] for example in examples),
                          f"{row['id']}: introduce {tactic} with an inline usage example before play")
        variant = row["variant_of"]
        if variant:
            check(variant in rows_by_id and variant != row["id"], row)
            base = rows_by_id[variant]
            check(not base["variant_of"] and base["mode"] != mode, row)
            base_entry = data["worlds"]["nodes"][base["world"]]["levels"][int(base["level"]) - 1]
            check(base_entry["statement"] == entry["statement"], f"variant statement mismatch: {row['id']}")
            audit.append(f"audit_level MyGame.{world}.level{level} against MyGame.{base['world']}.level{base['level']}")
        else:
            check(entry["statement"] not in prompts, f"duplicate statement: {row['id']}")
            prompts[entry["statement"]] = row["id"]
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
