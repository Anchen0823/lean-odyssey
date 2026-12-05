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
Introduction "绘图师发现某个误差流的每项最终接近非零值 a。即使还没有计算部分和，他也想判断这个级数能否收敛。\n\n级数可求和的必要条件是通项趋于零。假设 f 可求和，就会得到与题面给出的非零极限相冲突的第二个极限。"

Statement (f : ℕ → ℝ) (a : ℝ) (ha : a ≠ 0) (h : Tendsto f atTop (𝓝 a)) : ¬ Summable f := by
  Hint "引入可求和假设 hs，使用 `hs.tendsto_atTop_zero` 得到通项趋零的证明。"
  Hint (hidden := true) "用 `tendsto_nhds_unique h hs.tendsto_atTop_zero` 得到 a=0，再交给 ha。"
  intro hs
  exact ha (tendsto_nhds_unique h hs.tendsto_atTop_zero)

Conclusion "通项不趋零足以否定级数收敛；但通项趋零只是必要条件，并不能单凭这一点证明可求和。"

/-- 可求和序列的通项趋于零。 -/
TheoremDoc Summable.tendsto_atTop_zero as "Summable.tendsto_atTop_zero" in "极限与级数"

/-- 同一序列在实数中不可能趋向两个不同的点。 -/
TheoremDoc tendsto_nhds_unique as "tendsto_nhds_unique" in "极限与级数"
NewTheorem Summable.tendsto_atTop_zero tendsto_nhds_unique
