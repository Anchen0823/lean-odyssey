import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 1
Title "失败后不执行下一步"
Introduction "函数之城的转运系统现在允许某一阶段失败。`Option β` 表示可能返回 β 类型的值：`some y` 是成功，`none` 是失败。\n\n`Option.bind` 将两个可能失败的阶段串联。只有第一阶段返回 some 时，才会将内部值交给下一阶段。题面已知第一阶段失败，请验证整体的返回结果。"

Statement {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) (fail : f x=none) : (f x).bind g=none := by
  Hint "先用 `rw [fail]` 将第一阶段的结果替换成 none。"
  Hint (hidden := true) "展开 `Option.bind` 的失败分支，试用 `rfl`。"
  rw [fail]
  rfl

Conclusion "失败会沿流水线传递，即使两个阶段的输出类型不同。它是程序行为的一部分，而不是一个没有解释的异常结果。"

/-- 把只在成功时执行的后续步骤接到部分计算之后。 -/
DefinitionDoc Option.bind as "Option.bind" in "部分函数与成功轨迹"
NewDefinition Option.bind
