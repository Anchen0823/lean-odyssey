import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 3
Title "看见两个端点的价值"
Introduction "调度员给出三个位置，收益为 8、9、8。直觉上中间的 9 最大，但工程师提出另一个可能收益更高的方案。\n\n`optimum` 是课程中的递归最优值规格。计算这条具体路径的规格值，并另外为选择两个端点的记录构造 `Feasible` 证明。"

Statement : optimum [8,9,8]=16 ∧ Feasible [8,9,8] [8,8] := by
  Hint "数值等式可以按 optimum 的定义计算。合法性证明需要表达选择首项、跳过中间项以及选择末项。"
  Hint (hidden := true) "使用 `exact ⟨rfl, Feasible.take 8 9 (Feasible.last 8)⟩`。"
  exact ⟨rfl, Feasible.take 8 9 (Feasible.last 8)⟩

Conclusion "选择两个端点获得 16，比只选择中间的 9 更好。这既验证了一个可行方案，也揭示了仅按局部最大收益选择的局限。"

/-- 按选取或跳过首项的两个分支定义最高得分。 -/
DefinitionDoc OdysseyPath.optimum as "OdysseyPath.optimum" in "路径选择与动态规划"

/-- 单点路径允许选择该点。 -/
TheoremDoc OdysseyPath.Feasible.last as "OdysseyPath.Feasible.last" in "路径选择与动态规划"
NewDefinition OdysseyPath.optimum
NewTheorem OdysseyPath.Feasible.last
