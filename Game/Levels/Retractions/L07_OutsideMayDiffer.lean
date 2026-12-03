import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 7
Title "像外恢复值可以不同"
Introduction "构造从自然数到带空值自然数的两个解码器；两者都撤销 some，却给 none 指定不同结果。\n\n相关练习：[恢复规则在像上唯一](../retractions/6)。"

Statement : ∃ g h : Option ℕ → ℕ, LeftInverse g some ∧ LeftInverse h some ∧ g none ≠ h none := by
  Hint "在 some x 处必须返回 x。"
  Hint (hidden := true) "像外只有 none，可任取两个不同默认值。 输入 `exact ⟨fun x => x.getD 0,fun x => x.getD 1,fun _ => rfl,fun _ => rfl,by decide⟩`。"
  exact ⟨fun x => x.getD 0,fun x => x.getD 1,fun _ => rfl,fun _ => rfl,by decide⟩

Conclusion "仅靠左逆不能强迫像外的恢复值相同。"

/-- 在 some 情形返回所存值，在 none 情形使用指定默认值。 -/
DefinitionDoc Option.getD as "Option.getD" in "函数与等价"
NewDefinition Option.getD
