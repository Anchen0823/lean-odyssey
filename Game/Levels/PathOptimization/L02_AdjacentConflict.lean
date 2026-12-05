import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 2
Title "相邻的两个位置不能全选"
Introduction "调度员尝试同时选择只有两个相邻位置的路径，其收益分别为 3 和 4。工程师要用合法性关系拒绝这份方案。\n\n`Feasible` 的构造子描述合法选择的方式。假设方案可行，再按证据的构造方式分析，检查每种方式是否真的能产生这两个选择。"

Statement : ¬ Feasible [3,4] [3,4] := by
  Hint "引入假设 h，然后 `cases h`，分别考察跳过首项与选择首项的可能性。"
  Hint (hidden := true) "跳过首项后只剩一个位置，无法选出两项；选取首项后必须跳过下一项。继续对尾部证据使用 `cases`。"
  intro h
  cases h with
  | skip _ tail => cases tail with | skip _ impossible => cases impossible
  | take _ _ tail => cases tail

Conclusion "相邻约束是位置上的约束，而不是收益大小上的约束。即使两项收益都很高，也不能违反可行性规格。"

/-- 选择首项、跳过邻项并接上合法尾方案。 -/
TheoremDoc OdysseyPath.Feasible.take as "OdysseyPath.Feasible.take" in "路径选择与动态规划"
NewTheorem OdysseyPath.Feasible.take
