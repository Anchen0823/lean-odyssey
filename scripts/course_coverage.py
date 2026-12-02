"""Compare the planning subjects with registered game coordinates and distinct prompts."""

import csv
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def read_table(name):
    with (ROOT / "curriculum" / name).open(encoding="utf-8", newline="") as stream:
        return list(csv.DictReader(stream, delimiter="\t"))


def subject_report(levels):
    subjects = read_table("subjects.tsv")
    identifiers = [subject["subject"] for subject in subjects]
    if len(identifiers) != len(set(identifiers)):
        raise ValueError("duplicate planning subject")
    assigned = {}
    for subject in subjects:
        for world in subject["worlds"].split():
            if world in assigned:
                raise ValueError(f"world assigned twice: {world}")
            assigned[world] = subject["subject"]
    actual = {row["world"] for row in levels}
    if actual != assigned.keys():
        raise ValueError(f"unmapped worlds: {sorted(actual - assigned.keys())}; "
                         f"unknown mapped worlds: {sorted(assigned.keys() - actual)}")
    counts = Counter(assigned[row["world"]] for row in levels)
    distinct = Counter(assigned[row["world"]] for row in levels if not row["variant_of"])
    challenges = Counter(assigned[row["world"]] for row in levels if row["mode"] == "挑战")
    result = []
    for subject in subjects:
        key = subject["subject"]
        result.append((key, subject["name"], int(subject["planned"]),
                       counts[key], distinct[key], challenges[key]))
    return result


if __name__ == "__main__":
    print("| 课程方向 | 规划参考 | 游戏坐标 | 不同题面 | 无提示挑战 |")
    print("| --- | ---: | ---: | ---: | ---: |")
    report = subject_report(read_table("levels.tsv"))
    for code, name, target, count, distinct, challenges in report:
        print(f"| {code} {name} | {target} | {count} | {distinct} | {challenges} |")
    totals = [sum(row[i] for row in report) for i in range(2, 6)]
    print("| 合计 | " + " | ".join(map(str, totals)) + " |")
