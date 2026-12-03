import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 1
Title "失败后不执行下一步"
Introduction "给定第一阶段在输入 x 处返回 none，证明无论第二阶段怎样实现，组合结果也返回 none。\n\n相关练习：[像外恢复值可以不同](../retractions/7)。"

Statement {α β γ : Type*} (f : α → Option β) (g : β → Option γ) (x : α) (fail : f x=none) : (f x).bind g=none := by
  Hint "Option.bind 根据第一步的返回值决定是否调用后一步。输入 `rw [fail]`。"
  Hint (hidden := true) "把已知的失败值代入定义。"
  rw [fail]
  Hint (strict := true) "让 Lean 直接按定义计算等式两边。如果它们算成同一项，这个目标就完成了。输入 `rfl`。"
  rfl

Conclusion "失败可以在不同输出类型之间传递。"

/-- 把只在成功时执行的后续步骤接到部分计算之后。 -/
DefinitionDoc Option.bind as "Option.bind" in "算法与编码"
NewDefinition Option.bind
