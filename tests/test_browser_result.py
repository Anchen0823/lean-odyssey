import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from check_browser_result import checked_examples


class BrowserResultTest(unittest.TestCase):
    def test_success(self):
        self.assertEqual(checked_examples('### Result\r\n["first", "second"]\r\n### Ran Playwright code\r\n'), ["first", "second"])

    def test_an_error_overrides_a_result(self):
        with self.assertRaisesRegex(ValueError, "assertion error"):
            checked_examples('### Result\n["first"]\n### Error\nError: timeout')

    def test_missing_empty_and_malformed_results_fail(self):
        for text in ["", "### Result\n[]", "### Result\n{}", "### Result\ntruncated", '### Result\n[""]']:
            with self.subTest(text=text), self.assertRaises(ValueError):
                checked_examples(text)


if __name__ == "__main__":
    unittest.main()
