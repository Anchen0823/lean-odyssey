import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 4
Title "总函数作为部分函数的单位"
Introduction "维修师想在流水线中插入一段什么也不改变、永远成功的操作。`some` 可以将普通值包装成一次成功的部分计算。\n\n本关要分别验证在原阶段之前包装输入，以及在原阶段之后重新包装结果，都不会改变最终行为。"

Statement {α β : Type*} (f : α → Option β) (x : α) : (some x).bind f=f x ∧ (f x).bind some=f x := by
  Hint "先 `constructor`。左侧按定义将 x 传给 f；右侧需要检查 f x 的两种构造。"
  Hint (hidden := true) "第一支 `rfl`；第二支 `cases f x <;> rfl`。"
  constructor
  · rfl
  · cases f x <;> rfl

Conclusion "`some` 是 Option 组合中的单位操作。插入这样的阶段不改变返回结果，包括原计算失败的情形。"
