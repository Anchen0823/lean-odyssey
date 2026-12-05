import Game.Metadata
import Mathlib.Data.Set.Image
import Mathlib.Logic.Equiv.Set

open Function

World "Retractions"
Level 7
Title "像外恢复值可以不同"
Introduction "通信站用 `some n` 保存自然数，而 `none` 表示收到一个不属于实际编码范围的空记录。工程师可以为这种非法记录设计不同的默认值。\n\n`Option.getD` 在有值时返回原值，在 none 时返回指定默认值。本关需要构造两种左逆，同时证明它们在 none 上不同。"

Statement : ∃ g h : Option ℕ → ℕ, LeftInverse g some ∧ LeftInverse h some ∧ g none ≠ h none := by
  Hint "两个函数在 `some n` 上都应返回 n。为 none 选择两个不同的自然数即可。"
  Hint (hidden := true) "试用 `fun x => x.getD 0` 与 `fun x => x.getD 1`；往返等式用 `rfl`，默认值不同用 `decide`。"
  exact ⟨fun x => x.getD 0,fun x => x.getD 1,fun _ => rfl,fun _ => rfl,by decide⟩

Conclusion "左逆定律只约束实际编码上的取值。像外的默认行为需要额外规格来确定，不能从左逆性质直接推出。"

/-- 在 some 情形返回所存值，在 none 情形使用指定默认值。 -/
DefinitionDoc Option.getD as "Option.getD" in "函数与等价"
NewDefinition Option.getD
