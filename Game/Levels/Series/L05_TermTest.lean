import Game.Metadata
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

World "Series"
Level 5
Title "用通项极限证伪"
Introduction "若实数序列的通项趋于一个非零值，它作为级数不能收敛。"

Statement (f : ℕ → ℝ) (a : ℝ) (ha : a ≠ 0) (h : Tendsto f atTop (𝓝 a)) : ¬ Summable f := by
  Hint "假定可求和，通项就必须趋于零。"
  Hint (hidden := true) "比较同一序列的两个极限。"
  intro hs
  exact ha (tendsto_nhds_unique h hs.tendsto_atTop_zero)

Conclusion "通项不趋零足以证伪，可求和性还需要更多证据。"

/-- 可求和序列的通项趋于零。 -/
TheoremDoc Summable.tendsto_atTop_zero as "Summable.tendsto_atTop_zero" in "极限与级数"

/-- 同一序列在实数中不可能趋向两个不同的点。 -/
TheoremDoc tendsto_nhds_unique as "tendsto_nhds_unique" in "极限与级数"
NewTheorem Summable.tendsto_atTop_zero tendsto_nhds_unique
