"""Freeze a compiled stable curriculum, preserving each level's saved coordinate and statement."""

import argparse
import csv
import io
import json
import re
from collections import Counter
from pathlib import Path

from course_compatibility import statement_hash

ROOT = Path(__file__).resolve().parents[1]


def snapshot():
    with (ROOT / "curriculum/levels.tsv").open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    game = json.loads((ROOT / ".lake/gamedata/game.json").read_text(encoding="utf-8"))
    if Counter(row["world"] for row in rows) != game["worldSize"]:
        raise ValueError("Compiled world sizes differ from the catalog. Rebuild the game first.")
    output = io.StringIO()
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(["id", "world", "level", "statement_sha256"])
    for row in rows:
        levels = game["worlds"]["nodes"][row["world"]]["levels"]
        prompt = levels[int(row["level"]) - 1]["statement"]
        writer.writerow([row["id"], row["world"], row["level"], statement_hash(prompt)])
    return output.getvalue().encode("utf-8")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("version", help="stable major.minor.patch version")
    parser.add_argument("--check", action="store_true", help="compare with the stored snapshot")
    args = parser.parse_args()
    if not re.fullmatch(r"(0|[1-9][0-9]*)(\.(0|[1-9][0-9]*)){2}", args.version):
        parser.error("expected a stable version such as 1.0.0")
    path = ROOT / "curriculum/releases" / (args.version + ".tsv")
    frozen = snapshot()
    if args.check:
        if path.read_bytes().replace(b"\r\n", b"\n") != frozen:
            parser.exit(1, "Snapshot differs from the compiled curriculum.\n")
    else:
        with path.open("xb") as stream:
            stream.write(frozen)
    print(f"Verified {len(frozen.splitlines()) - 1} coordinates for {args.version}.")


if __name__ == "__main__":
    main()
