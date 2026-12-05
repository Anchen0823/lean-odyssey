import Game.Metadata
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Filter
open scoped Topology BigOperators

World "Series"
Level 6
Title "缩放几何级数"
Introduction "每轮的量都是上一轮的 r 倍，起始值为 a。利用 0 ≤ r < 1 求所有轮次的总量。\n\n相关练习：[用通项极限证伪](../series/5)。"

Statement (a r : ℝ) (hr : 0 ≤ r) (h1 : r < 1) : (∑' n : ℕ, a*r^n) = a*(1-r)⁻¹ := by
  Hint "先求出首项为一的几何级数，再把首项系数乘入。"
  Hint (hidden := true) "用 HasSum 得出 tsum 等式前需要有实际的收敛证明。 输入 `exact ((hasSum_geometric_of_lt_one hr h1).mul_left a).tsum_eq`。"
  exact ((hasSum_geometric_of_lt_one hr h1).mul_left a).tsum_eq

Conclusion "首项可以是任意实数，收敛条件限制的是公比。"

/-- 给公比非负且严格小于一的几何级数求和。 -/
TheoremDoc hasSum_geometric_of_lt_one as "hasSum_geometric_of_lt_one" in "极限与级数"

/-- 计算公比非负且严格小于一的几何总和。 -/
TheoremDoc tsum_geometric_of_lt_one as "tsum_geometric_of_lt_one" in "极限与级数"
NewTheorem hasSum_geometric_of_lt_one tsum_geometric_of_lt_one
