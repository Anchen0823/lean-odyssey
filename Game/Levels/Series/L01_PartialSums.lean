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
Introduction "分析之海的航图修复公式包含无穷多项，但船上的设备每次只能计算有限项。绘图师需要知道，计算到足够大的 N 后，结果能否达到指定精度。\n\n`HasSum f s` 是无穷和等于 s 的证书；对自然数索引，它蕴含前 N 项部分和收敛到 s。`∀ᶠ N in atTop` 表示从某个足够大的下标开始，性质一直成立。"

Statement (f : ℕ → ℝ) (s : ℝ) (h : HasSum f s) (ε : ℝ) (he : 0 < ε) : ∀ᶠ N in atTop, dist (∑ i ∈ Finset.range N, f i) s < ε := by
  Hint "先用 `h.tendsto_sum_nat` 将无穷和证书变成部分和列的收敛证明。"
  Hint (hidden := true) "`exact (Metric.tendsto_nhds.mp h.tendsto_sum_nat) ε he`。"
  exact (Metric.tendsto_nhds.mp h.tendsto_sum_nat) ε he

Conclusion "无穷和证书不仅给出一个形式上的和值，还能提供部分和最终满足的距离界。下一步会区分这样的证书与单独的和值表达式。"

/-- 级数的有限部分和趋于给定值的证书。 -/
DefinitionDoc HasSum as "HasSum" in "极限与微积分"

/-- 自然数部分和趋于级数给定的和。 -/
TheoremDoc HasSum.tendsto_sum_nat as "HasSum.tendsto_sum_nat" in "极限与级数"

/-- 用任意正误差刻画趋于给定点。 -/
TheoremDoc Metric.tendsto_nhds as "Metric.tendsto_nhds" in "极限与级数"
NewDefinition HasSum
NewTheorem HasSum.tendsto_sum_nat Metric.tendsto_nhds
