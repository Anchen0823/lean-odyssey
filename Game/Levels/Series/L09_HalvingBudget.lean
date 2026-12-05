import Game.Levels.Series.L08_GeometricTail
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

World "Series"
Level 9
Title "挑战：二分预算的剩余额度"
Introduction "航程预算最初为 2，每轮依次支出 1、1/2、1/4 等。调度员要求证明任何有限轮次后预算都不会为负，并验证每执行一轮后剩余预算恰好减半。\n\n这是独立综合挑战。目标是一个合取，需要同时证明剩余量非负和下一轮的递推等式。"

Statement (k : ℕ) : 0 ≤ (2:ℝ)-(∑ i ∈ Finset.range k, (1/2:ℝ)^i) ∧ 2-(∑ i ∈ Finset.range (k+1), (1/2:ℝ)^i) = (2-(∑ i ∈ Finset.range k, (1/2:ℝ)^i))/2 := by
  have tail := OdysseySeries.tail (1/2) (by norm_num) (by norm_num) k
  have next := OdysseySeries.tail (1/2) (by norm_num) (by norm_num) (k+1)
  norm_num at tail next
  constructor
  · rw [tail]
    positivity
  · rw [tail,next,pow_succ]
    ring

Conclusion "将一般几何级数余项公式应用于公比 1/2，便得到显式的剩余量。它不仅保证预算始终非负，还提供了可直接用于迭代程序的更新规则。"
