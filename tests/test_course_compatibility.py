"""A changed declaration or route must not inherit an older completed save."""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import course_compatibility as compat


class ReleaseCompatibilityTest(unittest.TestCase):
    def setUp(self):
        self.row = {"id": "logic.id", "world": "Logic", "level": "1"}
        self.game = {"worlds": {"nodes": {"Logic": {"levels": [{"statement": "example : P → P"}]}}}}
        self.old = {**self.row, "statement_sha256": compat.statement_hash("example : P → P")}

    def verify(self, rows):
        return compat.verify_release(rows, self.game, [self.old], "0.4.0")

    def test_new_lessons_can_be_appended(self):
        self.assertEqual(self.verify([self.row, {**self.row, "id": "new", "level": "2"}]), 1)

    def test_published_coordinate_is_stable(self):
        with self.assertRaisesRegex(ValueError, "coordinate moved: logic.id"):
            self.verify([{**self.row, "level": "2"}])

    def test_published_statement_is_stable(self):
        self.game["worlds"]["nodes"]["Logic"]["levels"][0]["statement"] = "example : P ∨ P"
        with self.assertRaisesRegex(ValueError, "statement changed: logic.id"):
            self.verify([self.row])

    def test_missing_id_is_reported(self):
        with self.assertRaisesRegex(ValueError, "level removed: logic.id"):
            self.verify([])


if __name__ == "__main__":
    unittest.main()
