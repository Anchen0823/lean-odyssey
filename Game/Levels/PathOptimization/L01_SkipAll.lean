import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 1
Title "总能选择空方案"
Introduction "科研竞技场收到一份补给路径规划任务：每个位置有一个自然数收益，不能同时选择相邻位置。课程使用归纳关系 `Feasible xs chosen` 表示 chosen 是从输入路径 xs 中得到的合法收益记录。\n\n先证明空方案总是可行，建立优化问题的存在性基础。"

Statement (xs : List ℕ) : Feasible xs [] := by
  Hint "对 xs 做列表归纳。空路径使用 `Feasible.empty`；非空路径跳过首位置。"
  Hint (hidden := true) "cons 分支用 `exact Feasible.skip x ih`，其中 ih 是尾部空方案的合法性证明。"
  induction xs with
  | nil => exact Feasible.empty
  | cons x _ ih => exact Feasible.skip x ih

Conclusion "空方案不选择任何位置，因此不会产生相邻冲突。每个输入至少有一个可行方案，后续才有讨论最大收益的基础。"

/-- 从带权路径选出非相邻位置的归纳证据。 -/
DefinitionDoc OdysseyPath.Feasible as "OdysseyPath.Feasible" in "路径选择与动态规划"

/-- 空路径可采用空方案。 -/
TheoremDoc OdysseyPath.Feasible.empty as "OdysseyPath.Feasible.empty" in "路径选择与动态规划"

/-- 舍去首项保留尾路径的合法选择。 -/
TheoremDoc OdysseyPath.Feasible.skip as "OdysseyPath.Feasible.skip" in "路径选择与动态规划"
NewDefinition OdysseyPath.Feasible
NewTheorem OdysseyPath.Feasible.empty OdysseyPath.Feasible.skip
