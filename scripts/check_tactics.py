"""Elaborate a working example for every non-disabled tactic in each level's imports."""

import csv
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]


def main():
    fixture = (ROOT / "tests/tactic_examples.lean").read_text(encoding="utf-8")
    parts = re.split(r"^-- (\w+)\n", fixture, flags=re.MULTILINE)
    examples = dict(zip(parts[1::2], parts[2::2], strict=True))

    # The proof server prepends GameServer to the level source. Importing Game
    # here would leak tactic implementations from completely unrelated worlds.
    environments = {}
    pairs = 0
    tested = set()
    with (ROOT / "curriculum/levels.tsv").open(encoding="utf-8", newline="") as stream:
        levels = list(csv.DictReader(stream, delimiter="\t"))
    for row in levels:
        world, level = row["world"], row["level"]
        path = ROOT / "Game/Levels" / world / (row["module"] + ".lean")
        header, delimiter, _ = path.read_text(encoding="utf-8").partition('\nWorld "')
        if not delimiter:
            raise ValueError(f"Cannot find the level header in {path}")
        data = ROOT / f".lake/gamedata/level__{world}__{level}.json"
        tiles = json.loads(data.read_text(encoding="utf-8"))["tactics"]
        # Locked tiles can be unlocked in the player's save in another world.
        names = {t["name"] for t in tiles if not t["disabled"]}
        missing = names - examples.keys()
        if missing:
            raise ValueError(f"{world}/{level}: missing Lean examples for {sorted(missing)}")
        group = environments.setdefault(header, {})
        group[row["id"]] = names
        pairs += len(names)
        tested.update(names)

    for header, group in environments.items():
        names = sorted(set.union(*group.values()))
        source = "import GameServer\n" + header + "\n" + "\n".join(examples[n] for n in names)
        result = subprocess.run(["lake", "env", "lean", "--stdin"], cwd=ROOT,
                                input=source, capture_output=True, encoding="utf-8")
        if result.returncode:
            raise SystemExit(f"Tactic check failed in {', '.join(group)}:\n"
                             f"{result.stdout}{result.stderr}\n{source}")
    print(f"Verified {pairs} non-disabled entries, {len(tested)} tactics, "
          f"{len(levels)} levels and {len(environments)} distinct level headers.")


if __name__ == "__main__":
    main()
