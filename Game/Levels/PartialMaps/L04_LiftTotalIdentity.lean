import Game.Metadata
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Nat.Basic

World "PartialMaps"
Level 4
Title "总函数作为部分函数的单位"
Introduction "用 some 把恒等函数视为总能成功的部分函数，验证它在组合的前后两侧都是单位。"

Statement {α β : Type*} (f : α → Option β) (x : α) : (some x).bind f=f x ∧ (f x).bind some=f x := by
  Hint "左侧的成功包装直接传入 x。"
  Hint (hidden := true) "右侧把一次实际返回的值重新包装回去。"
  constructor
  · rfl
  · cases f x <;> rfl

Conclusion "这提供了在一个部分计算序列中插入空操作的条件。"
