import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 1
Title "失败后不执行下一步"
Introduction "给定第一阶段在输入 x 处返回 none，证明无论第二阶段怎样实现，组合结果也返回 none。"

Statement {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) (fail : f x=none) : (f x).bind g=none := by
  Hint "Option.bind 根据第一步的返回值决定是否调用后一步。"
  Hint (hidden := true) "把已知的失败值代入定义。"
  rw [fail]
  rfl

Conclusion "失败可以在不同输出类型之间传递。"

/-- 把只在成功时执行的后续步骤接到部分计算之后。 -/
DefinitionDoc Option.bind as "Option.bind" in "部分函数与成功轨迹"
NewDefinition Option.bind
