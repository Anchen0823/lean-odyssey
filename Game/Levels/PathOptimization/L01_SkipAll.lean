import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 1
Title "总能选择空方案"
Introduction "对任意长度的路径，证明一个位置也不选始终是合法方案。\n\n相关练习：[迁移一个满足赋值](../normalization/7)、[两个计数器的守恒量](../invariants/8)。"

Statement (xs : List ℕ) : Feasible xs [] := by
  Hint "按输入列表的结构归纳。输入 `induction xs`。"
  Hint (hidden := true) "若尾段支持空方案，首位置也可直接跳过。"
  induction xs with
  | nil =>
    Hint (strict := true) "对照左栏与目标。`Feasible.empty` 的类型正好是要交出的结论。输入 `exact Feasible.empty`。"
    exact Feasible.empty
  | cons x _ ih =>
    Hint (strict := true) "从 `Feasible.skip` 开始读：后面的参数用空格依次传入，括号里的表达式整体作为一个参数。输入 `exact Feasible.skip {x} {ih}`。"
    exact Feasible.skip x ih

Conclusion "这个证据保证每个输入的可行方案集合非空。"

/-- 从带权路径选出非相邻位置的归纳证据。 -/
DefinitionDoc OdysseyPath.Feasible as "OdysseyPath.Feasible" in "算法与编码"

/-- 空路径可采用空方案。 -/
TheoremDoc OdysseyPath.Feasible.empty as "OdysseyPath.Feasible.empty" in "路径与策略"

/-- 舍去首项保留尾路径的合法选择。 -/
TheoremDoc OdysseyPath.Feasible.skip as "OdysseyPath.Feasible.skip" in "路径与策略"
NewDefinition OdysseyPath.Feasible
NewTheorem OdysseyPath.Feasible.empty OdysseyPath.Feasible.skip
