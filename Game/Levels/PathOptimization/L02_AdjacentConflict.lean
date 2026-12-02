import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 2
Title "相邻的两个位置不能全选"
Introduction "证明在只有权重三和四的一段路径中，选择三和四的方案不合法。"

Statement : ¬ Feasible [3,4] [3,4] := by
  Hint "对输入长度两项的所有可能可行性构造分情况。"
  Hint (hidden := true) "若选第一项，下一项必须跳过；若跳过第一项，剩下的输入容不下两个选择。"
  intro h
  cases h with
  | skip _ tail => cases tail with | skip _ impossible => cases impossible
  | take _ _ tail => cases tail

Conclusion "合法性约束作用在位置上。两个位置即使很有价值也可能不能并取。"

/-- 选择首项、跳过邻项并接上合法尾方案。 -/
TheoremDoc OdysseyPath.Feasible.take as "OdysseyPath.Feasible.take" in "路径选择与动态规划"
NewTheorem OdysseyPath.Feasible.take
