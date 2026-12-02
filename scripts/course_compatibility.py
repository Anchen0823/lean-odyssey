"""Verify the published game coordinates and compiled statements used by student saves."""

import csv
import hashlib
import json


def statement_hash(statement):
    return hashlib.sha256(statement.replace("\r\n", "\n").encode("utf-8")).hexdigest()


def verify_release(rows, game, archived, version):
    current = {row["id"]: row for row in rows}
    seen = set()
    for old in archived:
        stable_id = old["id"]
        if stable_id in seen:
            raise ValueError(f"duplicate archived ID {stable_id} in {version}")
        seen.add(stable_id)
        row = current.get(stable_id)
        if row is None:
            raise ValueError(f"{version} saved level removed: {stable_id}")
        if (row["world"], row["level"]) != (old["world"], old["level"]):
            raise ValueError(f"{version} saved coordinate moved: {stable_id}")
        statement = game["worlds"]["nodes"][row["world"]]["levels"][int(row["level"]) - 1]["statement"]
        if statement_hash(statement) != old["statement_sha256"]:
            raise ValueError(f"{version} saved statement changed: {stable_id}")
    return len(seen)


def check_compatibility(root, rows, game):
    metadata = json.loads((root / "curriculum/version.json").read_text(encoding="utf-8"))
    if metadata["schemaVersion"] != 1:
        raise ValueError("unsupported course version schema")
    for release in metadata["compatibleWith"]:
        version = release["version"]
        manifest = root / "curriculum/releases" / (version + ".tsv")
        with manifest.open(encoding="utf-8", newline="") as stream:
            count = verify_release(rows, game, csv.DictReader(stream, delimiter="\t"), version)
        if count != release["levels"]:
            raise ValueError(f"{version} archive count differs: {count} != {release['levels']}")
        print(f"Verified {count} published coordinates and compiled statements from {version}.")
