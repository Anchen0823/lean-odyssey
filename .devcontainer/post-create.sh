#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

# The versioned manifest is shared with CI. Fetch the closure of the course imports.
lake exe cache get Mathlib.Basic.Real.Basic Mathlib.Data.Finset.Basic \
  Mathlib.Tactic.Use Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
lake build
