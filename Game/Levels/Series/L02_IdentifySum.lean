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
Introduction "同一实数序列的两个求和值都满足无穷和的定义，证明它们相等。\n\n相关练习：[从无穷和读出部分和极限](../series/1)。"

Statement (f : ℕ → ℝ) (s t : ℝ) (hs : HasSum f s) (ht : HasSum f t) : s=t := by
  Hint "同一部分和列在实数上只有一个极限。输入 `exact hs.unique ht`。"
  Hint (hidden := true) "也可把两个和都化到同一个 tsum。"
  exact hs.unique ht

Conclusion "唯一性允许用任何等价的求和证书识别答案。"

/-- 一个实数序列的无穷和唯一。 -/
TheoremDoc HasSum.unique as "HasSum.unique" in "极限与级数"

/-- 用收敛证书识别 tsum 的值。 -/
TheoremDoc HasSum.tsum_eq as "HasSum.tsum_eq" in "极限与级数"
NewTheorem HasSum.unique HasSum.tsum_eq
