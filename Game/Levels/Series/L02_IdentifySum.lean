import Game.Metadata
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

World "Series"
Level 2
Title "如何确定一个无穷和"
Introduction "两位绘图师分别计算同一个级数，并提交和值 s、t 及各自的无穷和证书。档案员需要核验他们是否可能得到不同的正确结果。\n\n在实数中，无穷和是唯一的。已知两份 `HasSum` 证明，不必再次估计部分和的误差，可以直接利用唯一性。"

Statement (f : ℕ → ℝ) (s t : ℝ) (hs : HasSum f s) (ht : HasSum f t) : s=t := by
  Hint "查看 `hs.unique`，它接受同一个级数的另一份求和证书。"
  Hint (hidden := true) "`exact hs.unique ht`。"
  exact hs.unique ht

Conclusion "同一个实数级数若具有两个求和证书，它们的和值必然相等。证明唯一性与实际计算和值是两个不同的任务。"

/-- 一个实数序列的无穷和唯一。 -/
TheoremDoc HasSum.unique as "HasSum.unique" in "极限与级数"

/-- 用收敛证书识别 tsum 的值。 -/
TheoremDoc HasSum.tsum_eq as "HasSum.tsum_eq" in "极限与级数"
NewTheorem HasSum.unique HasSum.tsum_eq
