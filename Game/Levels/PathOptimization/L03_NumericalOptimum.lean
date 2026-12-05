import Game.Metadata
import OdysseyPath

open OdysseyPath

World "PathOptimization"
Level 3
Title "看见两个端点的价值"
Introduction "给出权重八、九、八的小路径的最优值，并验证只选两个端点合法。\n\n相关练习：[相邻的两个位置不能全选](../pathoptimization/2)。"

Statement : optimum [8,9,8]=16 ∧ Feasible [8,9,8] [8,8] := by
  Hint "比较跳过首位置与选首位置并跳过下一项的两种收益。"
  Hint (hidden := true) "选择两个端点的证据从 take 和 last 构造。 输入 `exact ⟨rfl, Feasible.take 8 9 (Feasible.last 8)⟩`。"
  exact ⟨rfl, Feasible.take 8 9 (Feasible.last 8)⟩

Conclusion "局部最大权重未必属于整体最优方案。"

/-- 按选取或跳过首项的两个分支定义最高得分。 -/
DefinitionDoc OdysseyPath.optimum as "OdysseyPath.optimum" in "算法与编码"

/-- 单点路径允许选择该点。 -/
TheoremDoc OdysseyPath.Feasible.last as "OdysseyPath.Feasible.last" in "路径与策略"
NewDefinition OdysseyPath.optimum
NewTheorem OdysseyPath.Feasible.last
