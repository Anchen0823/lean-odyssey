import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 1
Title "总能选择空方案"
Introduction "对任意长度的路径，证明一个位置也不选始终是合法方案。"

Statement (xs : List ℕ) : Feasible xs [] := by
  Hint "按输入列表的结构归纳。"
  Hint (hidden := true) "若尾段支持空方案，首位置也可直接跳过。"
  induction xs with
  | nil => exact Feasible.empty
  | cons x _ ih => exact Feasible.skip x ih

Conclusion "这个证据保证每个输入的可行方案集合非空。"

/-- 从带权路径选出非相邻位置的归纳证据。 -/
DefinitionDoc OdysseyPath.Feasible as "OdysseyPath.Feasible" in "路径选择与动态规划"

/-- 空路径可采用空方案。 -/
TheoremDoc OdysseyPath.Feasible.empty as "OdysseyPath.Feasible.empty" in "路径选择与动态规划"

/-- 舍去首项保留尾路径的合法选择。 -/
TheoremDoc OdysseyPath.Feasible.skip as "OdysseyPath.Feasible.skip" in "路径选择与动态规划"
NewDefinition OdysseyPath.Feasible
NewTheorem OdysseyPath.Feasible.empty OdysseyPath.Feasible.skip
