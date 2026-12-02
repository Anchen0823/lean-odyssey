"""Check the structured result emitted by playwright-cli run-code."""

import json
import sys
from pathlib import Path


def checked_examples(output):
    lines = output.splitlines()
    if "### Error" in lines:
        raise ValueError("Playwright reported a browser or assertion error")
    if lines.count("### Result") != 1:
        raise ValueError("expected one Playwright result section")
    start = lines.index("### Result") + 1
    end = next((i for i in range(start, len(lines)) if lines[i].startswith("### ")), len(lines))
    examples = json.loads("\n".join(lines[start:end]))
    if not isinstance(examples, list) or not examples or not all(isinstance(item, str) and item.strip() for item in examples):
        raise ValueError("expected a nonempty list of completed browser checks")
    return examples


if __name__ == "__main__":
    try:
        examples = checked_examples(Path(sys.argv[1]).read_text(encoding="utf-8-sig"))
    except (IndexError, OSError, ValueError) as error:
        sys.exit(str(error))
    print(f"Checked {len(examples)} browser assertions.")
