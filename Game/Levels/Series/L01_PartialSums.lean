import Game.Metadata
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

World "Series"
Level 1
Title "从无穷和读出部分和极限"
Introduction "已知一列实数的无穷和为 s，证明可以取足够长的初始段，使部分和到 s 的距离小于任意正误差。\n\n相关练习：[为递减倒数列选阈值](../limits/7)、[前 n 个奇数的和](../bigops/8)。"

Statement (f : ℕ → ℝ) (s : ℝ) (h : HasSum f s) (ε : ℝ) (he : 0 < ε) : ∀ᶠ N in atTop, dist (∑ i ∈ Finset.range N, f i) s < ε := by
  Hint "先把无穷和转化为前 N 项之和的极限。"
  Hint (hidden := true) "度量空间的极限能对每个正误差给出最终成立的距离界。 输入 `exact (Metric.tendsto_nhds.mp h.tendsto_sum_nat) ε he`。"
  exact (Metric.tendsto_nhds.mp h.tendsto_sum_nat) ε he

Conclusion "无穷和证书可以用于回答具体的误差问题。"

/-- 级数的有限部分和趋于给定值的证书。 -/
DefinitionDoc HasSum as "HasSum" in "极限与微积分"

/-- 自然数部分和趋于级数给定的和。 -/
TheoremDoc HasSum.tendsto_sum_nat as "HasSum.tendsto_sum_nat" in "极限与级数"

/-- 用任意正误差刻画趋于给定点。 -/
TheoremDoc Metric.tendsto_nhds as "Metric.tendsto_nhds" in "极限与级数"
NewDefinition HasSum
NewTheorem HasSum.tendsto_sum_nat Metric.tendsto_nhds
